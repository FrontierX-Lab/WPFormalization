import Papers.WP.Proof.Spectral.CriticalMatching.HuangPrefixCDF.SmoothTail
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.RetainedWindowMean
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.ActualMean
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.HuangPrefixCDF
open Set Filter MeasureTheory
open WP.External WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.ActualPrefix
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount
open scoped ENNReal _root_.Topology

/-- Sharp CLOSED-prefix upper bound for the SAME actual operator, against the
literal canonically characterized Huang multiplier tail. The source smooth
mean, finite polynomial DATA and smooth tests are supplied by proved producers.
No eta/model identity, atom exclusion, expected mean or law is a field. -/
theorem actual_huang_prefix_cdf_upper {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)
    (RH:HuangSpectralRealization G H A S)(R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(V:ActualExceptionalRealization G H A b)(n:ℕ→ℕ)(c:ℝ)
    (hc:0<c)(hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0<t)(ht4:t<1/4) :
    ∀ε:ℝ,0<ε → ∀ᶠg in atTop,
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g)) ∧
      (∫X:G.Moduli g (n g) (fun _=>0),
        (sourcePositiveCount W hGraph R g (n g) t X).toReal ∂wpProbability G g (n g)) ≤
        c^2/2*(V.eta {x:AboveOne | exceptionalMultiplier b t≤x.val}).toReal+ε := by
  obtain ⟨d⟩:=ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  intro ε hε
  let K:ℝ:=c^2/2
  have hK:0<K:=by dsimp only [K];positivity
  let δ:ℝ:=ε/(2*K)
  have hδ:0<δ:=by dsimp only [δ];positivity
  obtain ⟨u,ψ,htu,hu4,hψ,hbounds,hone,hzero,hmu⟩:=
    actual_exceptional_prefix_smooth_supply V t ht0 ht4 δ hδ
  have hcount (e : ℝ) (he : 0<e) (he4 : e<1/4) :=
    NormalSourceMean.critical_sequence_compact_low_count_of_smooth_trace
      G H A B W D S RH b d V id n c tendsto_id hc hn (1/4-e)
      (sub_pos.mpr he4) (sub_lt_self _ he)
  obtain ⟨_hsum,hI,hmean⟩:=NormalSourceMean.actual_source_critical_mean_with_data_from_sequence_count
    G H A B W D S RH b d V id n c tendsto_id hc hn hcount ψ hψ
  have hmeanBound:∀ᶠg in atTop,expectedExceptionalStatistic G S b g (n g) ψ≤
      c^2/2*(∫x,ψ x ∂V.measureOnReal)+ε/2 := by
    filter_upwards [hmean.eventually_lt_const (lt_add_of_pos_right _ (by positivity : (0:ℝ)<ε/2))]
      with g hg
    exact hg.le
  filter_upwards [hI,hmeanBound,eventually_ge_atTop 3] with g hIg hmg hgg
  have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
  have hp:=actual_point_prefix_le_smooth_statistic A B W hGraph S RH R b t u ht4 hu4 htu.le
    ψ (fun x=>(hbounds x).1) (fun ell hpos hel=>le_of_eq (hone ell hpos.le hel).symm)
      hzero g (n g) hs
  have hactual:=actual_prefix_integrable_of_smooth_statistic A B W hGraph S R b t ψ
    (fun x=>(hbounds x).1) g (n g) hs hIg hp
  have heq:(fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount W hGraph R g (n g) t X).toReal)=
      (fun X=>((actualLowPoint (literalFamily W hGraph g (n g) hs)
        (R.lowCounting g (n g) hs) X).toMeasure {e | e.val≤t}).toReal):=by
    funext X
    exact congrArg ENNReal.toReal (sourcePositiveCount_of_stable W hGraph R g (n g) hs t X)
  rw [←heq] at hactual
  refine ⟨hactual.1,?_⟩
  have hKδ:K*δ=ε/2:=by
    dsimp only [δ]
    field_simp [hK.ne']
  calc
    _ ≤ expectedExceptionalStatistic G S b g (n g) ψ:=hactual.2
    _ ≤ c^2/2*(∫x,ψ x ∂V.measureOnReal)+ε/2:=hmg
    _ ≤ K*((V.eta {x:AboveOne | exceptionalMultiplier b t≤x.val}).toReal+δ)+ε/2:=
      add_le_add (mul_le_mul_of_nonneg_left hmu hK.le) le_rfl
    _ = _:=by rw [mul_add,hKδ];dsimp only [K];ring

end WP.V5.Stage1.HuangPrefixCDF
