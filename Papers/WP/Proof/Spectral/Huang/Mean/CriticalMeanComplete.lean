import Papers.WP.Proof.Spectral.Huang.Mean.CriticalUnweightedMean

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource MeasureTheory Real Filter
open scoped _root_.Topology

/-- The WHOLE v5 critical multiplier-mean proposition for the same actual
surface/eigenspace realization. All smooth compact tests on (1,∞), including
those nonzero at a, are allowed. The constant mode is excluded before limits
and residual eigenvalues retain their multiplicities. Ordinary geometric and
spectral common-source instances remain explicitly conditional. -/
theorem critical_actual_mean_spectrum {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c)) :
    CriticalHuangMeanTarget G H A S b g n c := by
  intro ψ hψ
  let ξ := testQuotient ψ
  have hξ : ExceptionalTest ξ := testQuotient_exceptional ψ hψ
  have hcancel : (fun x : ℝ=>x*ξ x)=ψ := testQuotient_cancel ψ hψ
  have hcancelVal (x : AboveOne) : x.val*ξ x.val=ψ x.val := congrFun hcancel x.val
  have hm := critical_mean_weighted_test G H A B W S R b g n c hg hc0 hc ξ hξ
  refine ⟨?_,?_,?_⟩
  · obtain ⟨ε,_F,hε,_hεq,_hF,_hbound,hwindow⟩ := multiplier_test_window b ξ hξ
    intro i X
    have h := exceptional_terms_summable S R b X (fun x=>x*ξ x) (1/4-ε) (by linarith)
      (fun ell hpos hquarter=>(hwindow ell hpos hquarter).2)
    simpa only [hcancel] using h
  · simpa only [hcancel] using hm.1
  · simpa only [hcancel,hcancelVal] using hm.2

end WP.V5.Spectral.CriticalMeanProof
