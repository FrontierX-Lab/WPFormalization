import Papers.WP.Proof.Spectral.Huang.MeanSource.RealizedMeanWeighted
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalTestQuotient

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanSource
open WP.External WP.V5.Local.WPSource CriticalMeanProof MeasureTheory Real Filter
open scoped _root_.Topology

/-- Source-facing mean goal, with an ordinary canonically characterized measure
realization. No selected classical existence witness occurs in this TYPE. -/
def RealizedMeanTarget {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (S : SpectralGeometry H) (b : HuangBump) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ,ExceptionalTest ψ →
    (∀ (i : ℕ) (X : G.Moduli (g i) (n i) (fun _=>0)),Summable (exceptionalTerm S b X ψ)) ∧
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X ψ) (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) ψ) atTop
      (𝓝 (c^2/2 * ∫ x,ψ x ∂V.measureOnReal))

/-- The complete mean for EVERY ordinary realization satisfying the exact
actualκ fixed-n characterization. This is not a theorem for an arbitrary eta:
the mandatory source moments/jet/Radon/support/weighted identities are in V,
and none of them is a new critical mean or limiting conclusion. -/
theorem critical_actual_mean_with_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c)) :
    RealizedMeanTarget G H A S b V g n c := by
  intro ψ hψ
  let ξ := testQuotient ψ
  have hξ : ExceptionalTest ξ := testQuotient_exceptional ψ hψ
  have hcancel : (fun x : ℝ=>x*ξ x)=ψ := testQuotient_cancel ψ hψ
  have hcancelVal (x : AboveOne) : x.val*ξ x.val=ψ x.val := congrFun hcancel x.val
  have hm := critical_mean_with_realization_weighted G H A B W S R b V g n c hg hc0 hc ξ hξ
  refine ⟨?_,?_,?_⟩
  · obtain ⟨ε,_F,hε,_hεq,_hF,_hbound,hwindow⟩ := multiplier_test_window b ξ hξ
    intro i X
    have h := exceptional_terms_summable S R b X (fun x=>x*ξ x) (1/4-ε) (by linarith)
      (fun ell hpos hquarter=>(hwindow ell hpos hquarter).2)
    simpa only [hcancel] using h
  · simpa only [hcancel] using hm.1
  · rw [V.integral_measureOnReal ψ hψ.1.continuous]
    simpa only [hcancel,hcancelVal] using hm.2

/-- One ordinary canonical realization is obtained BEFORE every spectral
realization and every critical sequence/test. Its exact fixed-n actualκ
characterization is part of the result and contains no own limiting field.
The TYPE is independent of all classically chosen construction witnesses. -/
theorem exists_critical_mean_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ V : ActualExceptionalRealization G H A b,
      ∀ (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (_W : ClassicalWPSource B)
        (S : SpectralGeometry H) (_R : HuangSpectralRealization G H A S)
        (g n : ℕ → ℕ) (c : ℝ), Tendsto g atTop atTop → 0<c →
        Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget G H A S b V g n c := by
  obtain ⟨V⟩ := exists_actual_exceptional_realization G H A b
  refine ⟨V,?_⟩
  intro B W S R g n c hg hc0 hc
  exact critical_actual_mean_with_realization G H A B W S R b V g n c hg hc0 hc

end WP.V5.Spectral.CriticalMeanSource
