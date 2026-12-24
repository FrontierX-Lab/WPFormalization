import Papers.WP.Proof.Spectral.Funnel.SchulzeFactors.Factors
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.Pointwise

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.SchulzeFactors
open WP WP.External WP.V5.Spectral
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.SchulzeProposal
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set Complex Filter
open scoped _root_.Topology UpperHalfPlane MatrixGroups ENNReal

/-- OWN cancellation at the true spectral zero. The conclusion uses the
constructed dslope value at the pole, never totalized division 0/0. -/
theorem regularized_eq_holomorphic_factor (s:Waist) (Z R:ℂ→ℂ)
    (hd:1/2 < modelExponent s.val)
    (hR:AnalyticOnNhd ℂ R (rightHalfPlane (1/2)))
    (hfac:∀z∈rightHalfPlane (1/2),
      Z z=waistFactor s.val z*spectralFactor s.val z*R z) :
    ∀z∈rightHalfPlane (1/2),regularizedZeta Z s.val z=R z := by
  let d:ℂ := modelExponent s.val
  have hdp:d∈rightHalfPlane (1/2) := hd
  have hzero:Z d=0 := by
    rw [hfac d hdp]
    simp only [d,spectral_factor_at_exponent,mul_zero,zero_mul]
  intro z hz
  by_cases he:z=d
  · subst z
    have hDr : DifferentiableAt ℂ (waistFactor s.val) d :=
      ((waist_factor_differentiableOn s.val s.property) d (by
        change 0<d.re
        have hh:1/2<d.re := hdp
        linarith)).differentiableAt ((rightHalfPlane_isOpen 0).mem_nhds (by
          change 0<d.re
          have hh:1/2<d.re := hdp
          linarith))
    have hRr := (hR d hdp).differentiableAt
    have hp := (hDr.hasDerivAt.mul (spectral_factor_hasDerivAt s.val d)).mul hRr.hasDerivAt
    have hlocal:Z=ᶠ[𝓝 d](fun q=>waistFactor s.val q*spectralFactor s.val q*R q) := by
      filter_upwards [(rightHalfPlane_isOpen (1/2)).mem_nhds hdp] with q hq
      exact hfac q hq
    have hder:deriv Z d=waistFactor s.val d*(2*d-1)*R d := by
      rw [hlocal.deriv_eq]
      change deriv (waistFactor s.val*spectralFactor s.val*R) d=_
      rw [hp.deriv]
      simp only [Pi.mul_apply,d,spectral_factor_at_exponent,mul_zero,zero_mul,zero_add,add_zero]
    change regularizedZeta Z s.val (modelExponent s.val)=_
    rw [regularized_zeta_at_exponent]
    change deriv Z d/(waistFactor s.val d*(2*d-1))=R d
    rw [hder]
    have hD0 := waist_factor_ne_zero s.val s.property d (by
      change 0<d.re
      have hh:1/2<d.re := hdp
      linarith)
    have hd0:2*d-1≠0 := by
      intro hh
      have hr:2*modelExponent s.val-1=0 := by
        simpa [d] using congrArg Complex.re hh
      linarith
    exact mul_div_cancel_left₀ (R d) (mul_ne_zero hD0 hd0)
  · have hne:z≠(modelExponent s.val:ℂ) := he
    rw [regularized_zeta_eq_quotient Z s.val hzero z hne,hfac z hz]
    have hD0 := waist_factor_ne_zero s.val s.property z (by
      change 0 < z.re
      have hh:1/2<z.re := hz
      linarith)
    have hN0:spectralFactor s.val z≠0 := by
      rw [spectral_factor_eq_poles]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr (mirror_pole_ne s.val hd z hz))
    exact mul_div_cancel_left₀ (R z) (mul_ne_zero hD0 hN0)

/-- OWN application of an explicitly pending classical-small-spectrum
proposal. The input is a pure proposed ordinary proposition, NOT an eta,
mean, beta-bound field or a newly admitted theorem. Its source applicability
remains a Root-review gate until separately approved and proved. -/
theorem source_pinching_of_actual_small_spectrum_of_slices
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F:ActualFunnelFamily) (hSch:ActualSmallSpectrumRegularizationProposal F)
    (Z:Waist→ℂ→ℂ) (hZ:ActualZetaContinuation Z) :
    ActualPinchingRegularizationTarget Z := by
  obtain ⟨_hfinite,R,hR,hbound⟩ := hSch Z hZ
  have heq (s:Waist) : ∀z∈rightHalfPlane (1/2),regularizedZeta (Z s) s.val z=R s z := by
    apply regularized_eq_holomorphic_factor s (Z s) (R s) (actual_model_exponent_gt_half s) (hR s).1
    intro z hz
    have hf := ((hR s).2 z hz).2
    rw [source_three_phantom_factor s.val s.property z,
      actual_small_spectral_polynomial_of_slices D F s z] at hf
    exact hf
  intro S hS K hK hKh
  obtain ⟨c,C,hc,hC,hb⟩ := hbound S hS K hK hKh
  refine ⟨c,max c C,hc,le_max_left _ _,?_⟩
  intro s hs z hz
  rw [heq s z (hKh hz)]
  exact ⟨(hb s hs z hz).1,(hb s hs z hz).2.trans (le_max_right _ _)⟩

theorem source_pinching_of_actual_small_spectrum
    {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G) (A:HuangCarrierGeometry G H)
    (Bsrc:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc:ClassicalWPSource Bsrc) (Dsrc:ClassicalBorderedWPSource Wsrc A.bordered)
    (F:ActualFunnelFamily) (hSch:ActualSmallSpectrumRegularizationProposal F)
    (Z:Waist→ℂ→ℂ) (hZ:ActualZetaContinuation Z) :
    ActualPinchingRegularizationTarget Z :=
  source_pinching_of_actual_small_spectrum_of_slices Dsrc.slices F hSch Z hZ

end WP.V5.Spectral.SchulzeFactors
