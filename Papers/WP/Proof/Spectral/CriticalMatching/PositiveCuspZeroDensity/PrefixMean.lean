import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.RetainedWindowMean
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete
import Papers.WP.Proof.Spectral.Huang.ActualDomination.MeanUpper
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.PositiveCuspZeroDensity
open Set Filter MeasureTheory WP.External
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.ActualTraceReview WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.ActualDomination
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount
open scoped ENNReal _root_.Topology

/-- The +1 is retained in the actual quantitative count budget. -/
lemma zero_density_square_ratio (n:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 0)) :
    Tendsto (fun g:ℕ=>(n g+1:ℝ)^2/(g:ℝ)) atTop (𝓝 0) := by
  have hgen:Tendsto (fun g:ℕ=>(g:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hsqrt:Tendsto (fun g:ℕ=>Real.sqrt (g:ℝ)) atTop atTop:=by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hgen
  have hi:Tendsto (fun g:ℕ=>1/Real.sqrt (g:ℝ)) atTop (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  have hsum:Tendsto (fun g:ℕ=>(n g+1:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 0):=by
    convert hn.add hi using 1
    · funext g;ring
    · norm_num
  have hpow:=hsum.pow 2
  norm_num only [zero_pow (by norm_num : (2:ℕ)≠0)] at hpow
  apply hpow.congr'
  filter_upwards [eventually_ge_atTop 1] with g hg
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg g)]

private theorem actual_positive_cusp_zero_density_prefix_mean_of_huang_count {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)
    (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)
    (RH:HuangSpectralRealization G H A S)(R:SpectralClassicalRegularity W hGraph)
    (n:ℕ→ℕ) (t:ℝ) (ht4:t<1/4)
    (hI : ∀ᶠ g in atTop,
      Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G g (n g)))
    (hMean : Tendsto (fun g => huangExpectedPositiveCount G S g (n g) t) atTop (𝓝 0)) :
    (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
      sourcePositiveCount W hGraph R g (n g) t X ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  have hbound:∀ᶠg in atTop,
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g)) ∧
      (∫⁻X:G.Moduli g (n g) (fun _=>0),sourcePositiveCount W hGraph R g (n g) t X
        ∂wpProbability G g (n g))≤ENNReal.ofReal (huangExpectedPositiveCount G S g (n g) t):=by
    filter_upwards [hI,eventually_ge_atTop 3] with g hg hgg
    have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
    have hp(X:G.Moduli g (n g) (fun _=>0)):
        sourcePositiveCount W hGraph R g (n g) t X≤(huangPositiveCount S X t:ENNReal):=by
      rw [sourcePositiveCount_of_stable W hGraph R g (n g) hs t X]
      exact actual_low_measure_le_huang_count A B W hGraph S RH g (n g) hs X t ht4
    have hIp:=hg.mono'
      (sourcePositiveCount_measurable W hGraph R g (n g) t).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun X=>by
        rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        have hh:=ENNReal.toReal_mono (ENNReal.natCast_ne_top (huangPositiveCount S X t)) (hp X)
        exact hh.trans_eq (ENNReal.toReal_natCast _))
    refine ⟨hIp,?_⟩
    calc
      _ ≤ ∫⁻X:G.Moduli g (n g) (fun _=>0),(huangPositiveCount S X t:ENNReal)
          ∂wpProbability G g (n g):=lintegral_mono hp
      _ = ∫⁻X:G.Moduli g (n g) (fun _=>0),ENNReal.ofReal (huangPositiveCount S X t:ℝ)
          ∂wpProbability G g (n g):=lintegral_congr_ae
        (Eventually.of_forall fun X=>(ENNReal.ofReal_natCast (huangPositiveCount S X t)).symm)
      _ = _:= (ofReal_integral_eq_lintegral_ofReal hg
        (Eventually.of_forall fun _=>Nat.cast_nonneg _)).symm
  have hlim:=(ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hMean
  rw [ENNReal.ofReal_zero] at hlim
  refine ⟨hbound.mono (fun _ h=>h.1),?_⟩
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  filter_upwards [hbound,ENNReal.tendsto_nhds_zero.1 hlim ε hε] with g hg hgg
  exact hg.2.trans hgg

private theorem actual_positive_cusp_zero_density_prefix_mean_from_count {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)
    (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)
    (RH:HuangSpectralRealization G H A S)(R:SpectralClassicalRegularity W hGraph)
    (n:ℕ→ℕ)
    (hnpos:∀ᶠg in atTop,1≤n g)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (t:ℝ)(ht4:t<1/4)
    (hExpected : NormalSourceMean.CriticalExpectedCountBound G H S 1 (1/4-t)) :
    (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
      sourcePositiveCount W hGraph R g (n g) t X ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hcount⟩ := hExpected
  rw [show (1/4:ℝ)-(1/4-t)=t by ring] at hcount
  have hEnv := sequence_cusp_envelope id n 0 1 tendsto_id hn (by norm_num)
  have hBoth : ∀ᶠ g in atTop,
      Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G g (n g)) ∧
      huangExpectedPositiveCount G S g (n g) t ≤ C*(n g+1:ℝ)^2/g := by
    filter_upwards [hcount,hEnv,hnpos] with g hcg heg hng
    exact hcg (n g) hng heg
  have hBound : Tendsto (fun g:ℕ => C*(n g+1:ℝ)^2/g) atTop (𝓝 0) := by
    have h := (zero_density_square_ratio n hn).const_mul C
    rw [mul_zero] at h
    exact h.congr (fun g => by ring)
  have hMean : Tendsto (fun g => huangExpectedPositiveCount G S g (n g) t) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => Nat.cast_nonneg _)
      (hBoth.mono fun _ h => h.2) hBound
  exact actual_positive_cusp_zero_density_prefix_mean_of_huang_count
    G H A B W hGraph S RH R n t ht4 (hBoth.mono fun _ h => h.1) hMean

/-- A retained smooth test gives the zero-density expected closed-prefix
limit on the original positive-cusp surfaces. -/
theorem actual_positive_cusp_zero_density_prefix_mean {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)
    (RH:HuangSpectralRealization G H A S)(R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(n:ℕ→ℕ)
    (hnpos:∀ᶠg in atTop,1≤n g)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (t:ℝ)(ht0:0<t)(ht4:t<1/4) :
    (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
      sourcePositiveCount W hGraph R g (n g) t X ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum
    G H A B W D S RH b d
  obtain ⟨ψ,u,htu,hu,hψ,hPos,hOne,hZero⟩ := ActualPrefix.exists_prefix_smooth_test b t ht0 ht4
  let ξ := testQuotient ψ
  have hξ := testQuotient_exceptional ψ hψ
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b (2*V.extension.exponent+2) ξ hξ
  obtain ⟨σ,hσ,hI,hLimit⟩ := NormalSourceMean.critical_smooth_trace_to_second_difference_of_eventually_positive_cusps
    G H A B W D S RH b d V.extension id n 0 tendsto_id le_rfl hn hnpos ξ hξ a
  simp only [ξ,testQuotient_cancel ψ hψ] at hI hLimit
  let Q (g : ℕ) := huangPowerDegree σ g
  have hCount := NormalSourceMean.sequence_count_le_retained_test_mean A B W S RH b d.length t u
    d.length_ge_one ht0 htu hu ψ (fun x => (hPos x).1) hOne hZero id n Q
    (eventually_ge_atTop 3) hnpos (huangPowerDegree_tendsto σ hσ) hI
  have hTrace : Tendsto (fun g => expectedSmoothTrace A B W S RH g (n g) b d.length (Q g) ψ)
      atTop (𝓝 0) := by
    simpa only [id_eq,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul] using hLimit
  have hMean : Tendsto (fun g => huangExpectedPositiveCount G S g (n g) t) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => Nat.cast_nonneg _)
      (hCount.mono fun _ h => h.2)
    simpa only [id_eq,mul_zero] using hTrace.const_mul (2:ℝ)
  exact actual_positive_cusp_zero_density_prefix_mean_of_huang_count
    G H A B W hGraph S RH R n t ht4 (hCount.mono fun _ h => h.1) hMean

/-- The actual zero-density positive prefix tends to zero in expectation
with the native J.12 detector on the same WP surfaces. -/
theorem actual_positive_cusp_zero_density_prefix_mean_of_native_bruin {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)
    (RH:HuangSpectralRealization G H A S)(R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(d:HuangPolynomialData G H A b)(n:ℕ→ℕ)
    (hnpos:∀ᶠg in atTop,1≤n g)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (t:ℝ)(ht0:0<t)(ht4:t<1/4)
    (hNative : NativeBruinDetectorSource.{u,v,w,z} A B W b d.length (1/4-t) d.length_ge_one) :
    (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
      sourcePositiveCount W hGraph R g (n g) t X ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  have hε : 0 < 1/4-t := sub_pos.mpr ht4
  have hεq : 1/4-t < 1/4 := sub_lt_self _ ht0
  exact actual_positive_cusp_zero_density_prefix_mean_from_count G H A B W hGraph S RH R n
    hnpos hn t ht4
    (NormalSourceMean.critical_actual_expected_count_of_native_bruin G H A B W D S RH b d
      1 (1/4-t) (by norm_num) hε hεq hNative)

end WP.V5.Stage1.PositiveCuspZeroDensity
