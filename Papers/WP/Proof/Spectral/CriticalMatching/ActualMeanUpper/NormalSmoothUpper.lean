import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.ActualMean
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.ActualMeanUpper
open Set MeasureTheory Filter WP.External
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource WP.V5.Spectral.ActualPrefix
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount
open scoped ENNReal _root_.Topology

/-- Genuine actual upper smooth means: the exact characterized exceptional
realization is obtained from the proved normal source chain before all RH,
thresholds and tests. No mean, eta/model identity or law field is assumed. -/
theorem exists_actual_smooth_prefix_upper_realization {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(b:HuangBump) :
    ∃ V:ActualExceptionalRealization G H A b,
      ∀(S:SpectralGeometry H)(_RH:HuangSpectralRealization G H A S)
        (R:SpectralClassicalRegularity W hGraph)(n:ℕ→ℕ)(c:ℝ),0<c →
        Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
        ∀t u:ℝ,0<t → t<u → u<1/4 →
        ∃ψ:ℝ→ℝ,ExceptionalTest ψ ∧ (∀x,0≤ψ x ∧ ψ x≤1) ∧
          (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
            (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
          ∀ε:ℝ,0<ε → ∀ᶠg in atTop,
            (∫X:G.Moduli g (n g) (fun _=>0),
              (sourcePositiveCount W hGraph R g (n g) t X).toReal ∂wpProbability G g (n g)) ≤
              c^2/2*(∫x,ψ x ∂V.measureOnReal)+ε := by
  obtain ⟨V,hV⟩:=NormalSourceMean.exists_actual_source_critical_mean_realization G H A B W D b
  refine ⟨V,?_⟩
  intro S RH R n c hc hn t u ht htu hu
  obtain ⟨ψ,hψ,hbounds,hmajor⟩:=actual_prefix_smooth_expected_upper A B W hGraph S RH R b t u ht htu hu
  obtain ⟨_hsum,hI,hmean⟩:=hV S RH (fun g=>g) n c tendsto_id hc hn ψ hψ
  have hboth:∀ᶠg in atTop,
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g)) ∧
      (∫X:G.Moduli g (n g) (fun _=>0),
        (sourcePositiveCount W hGraph R g (n g) t X).toReal ∂wpProbability G g (n g)) ≤
        expectedExceptionalStatistic G S b g (n g) ψ := by
    filter_upwards [hI,eventually_ge_atTop 3] with g hIg hg
    have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
    have hh:=(hmajor g (n g) hs).2 hIg
    have heq:(fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal)=
        (fun X=>((actualLowPoint (literalFamily W hGraph g (n g) hs)
          (R.lowCounting g (n g) hs) X).toMeasure {e | e.val≤t}).toReal):=by
      funext X
      exact congrArg ENNReal.toReal (sourcePositiveCount_of_stable W hGraph R g (n g) hs t X)
    rw [←heq] at hh
    exact hh
  refine ⟨ψ,hψ,hbounds,hboth.mono (fun _ h=>h.1),?_⟩
  intro ε hε
  filter_upwards [hboth,hmean.eventually_lt_const (lt_add_of_pos_right _ hε)] with g hNg hmg
  exact hNg.2.trans hmg.le

end WP.V5.Stage1.ActualMeanUpper
