import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Polynomial
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Realization
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothTraceSequenceObjects

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open Set MeasureTheory Real Filter Polynomial
open scoped _root_.Topology

/-- The actual compressed smooth trace on eventually positive cusp
sequences, including zero limiting cusp density. -/
theorem critical_smooth_trace_to_second_difference_of_eventually_positive_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (E : CriticalMeanSource.ActualWeightedExtension G H A b)
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0≤c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (hn : ∀ᶠ i : ℕ in atTop,1≤n i)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (a : SmoothPolynomialApproximation b (2*E.exponent+2) ξ) :
    ∃ σ : ℝ,0<σ ∧
      (∀ᶠ i : ℕ in atTop,Integrable
        (fun X=>totalSmoothTrace A B W S R (g i) (n i) X b d.length (huangPowerDegree σ (g i))
          (fun x=>x*ξ x)) (wpProbability G (g i) (n i))) ∧
      Tendsto (fun i=>expectedSmoothTrace A B W S R (g i) (n i) b d.length
        (huangPowerDegree σ (g i)) (fun x=>x*ξ x)) atTop
        (𝓝 (c^2/2 * (E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ))) := by
  let M := c+1
  have hM : 0<M := by dsimp [M];linarith
  have henv := sequence_cusp_envelope g n c M hg hc (by dsimp [M];linarith)
  have hng := sequence_cusps_le_genus g n M hM hg henv
  obtain ⟨σ,hσ,hsmall,hpoly⟩ := critical_actual_polynomial_trace_fixed_data G H A B W D b d M hM
  have hσ2 : 2*σ≤1 := by
    have hd : (1:ℝ)≤d.degreeExponent := by exact_mod_cast d.degreeExponent_pos
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hd)]
  let Q : ℕ → ℕ := fun i=>huangPowerDegree σ (g i)
  let p : ℕ → Polynomial ℝ := fun i=>a.polynomial (Q i)
  let err : ℕ → ℝ := fun i=>huangPolynomialRemainder G H A b (g i) (n i) (Q i) (p i) d.length
  let corr : ℕ → ℝ := fun i=>(n i:ℝ)/(surfaceArea (g i) (n i)*truncationHeight d.length (Q i))
  have hQgrows : Tendsto Q atTop atTop := (huangPowerDegree_tendsto σ hσ).comp hg
  have hQ2 := hQgrows.eventually (eventually_ge_atTop 2)
  have hQpower : ∀ i : ℕ,(Q i:ℝ)≤(g i:ℝ)^σ := fun i=>huangPowerDegree_upper σ (g i)
  have hEerror := polynomial_error_tendsto_sequence M σ d.coefficientBase d.degreeExponent
    hM hsmall g n Q hg henv (Filter.Eventually.of_forall hQpower) hQgrows
  have hEbound : ∀ᶠ i : ℕ in atTop,err i≤
      criticalPolynomialError d.coefficientBase d.degreeExponent (g i) (n i) (Q i)*a.normBound := by
    filter_upwards [hg.eventually hpoly,hn,hQ2,henv] with i hpi hni hQi hei
    exact hpi (n i) (Q i) (p i) a.normBound hni hQi (hQpower i) hei
      (a.degree (Q i) (by omega)) (a.norm (Q i))
  have hE : Tendsto err atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun i=>by dsimp only [err,huangPolynomialRemainder];positivity)
      hEbound
    simpa only [mul_zero,mul_comm] using hEerror.const_mul a.normBound
  have happrox := approximation_trace_cost_sequence a σ hσ hσ2 g n hg hng
  have hcorr : Tendsto corr atTop (𝓝 0) :=
    truncation_mass_tendsto_sequence d.length (by linarith [d.length_ge_one]) g n Q hg hn hQgrows
  obtain ⟨g0,_hg0,hprob⟩ := eventually_all_cusps_probability G
  have hprobseq : ∀ᶠ i : ℕ in atTop,IsProbabilityMeasure (wpProbability G (g i) (n i)) := by
    filter_upwards [hg.eventually (eventually_ge_atTop g0)] with i hgi
    exact hprob (g i) hgi (n i)
  have hbase := hg.eventually (critical_actual_base_orbital_bound G H A B W D b d M hM)
  obtain ⟨C,hC,hbudget⟩ := expected_smooth_trace_budget G H A B W S R b d a.normBound a.normBound_nonneg
  have hboth : ∀ᶠ i : ℕ in atTop,
      Integrable (fun X=>totalSmoothTrace A B W S R (g i) (n i) X b d.length (Q i)
        (fun x=>x*ξ x)) (wpProbability G (g i) (n i)) ∧
      |expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i) (fun x=>x*ξ x)-
        firstCorrection G H A (n i) (huangPolynomialTest b (Polynomial.X*p i))/(g i:ℝ)|≤
        C*(((g i:ℝ)+(n i:ℝ)*(Q i:ℝ)^2)*a.error (Q i)+err i+corr i) := by
    filter_upwards [hg.eventually (eventually_ge_atTop 3),hn,hQ2,henv,hbase,hprobseq]
      with i hgi hni hQi hei hbi hprobI
    have hs : WP.Stable (g i) (n i) := by unfold WP.Stable;omega
    have hb := hbudget ξ hξ (g i) (n i) (Q i) hgi hni (by omega) hprobI
      (p i) (a.error (Q i)) (a.error_nonneg _) (a.degree _ (by omega)) (a.norm _)
      (a.sup_error _) (hbi (n i) hei)
    simpa only [expectedSmoothTrace,totalSmoothTrace,dite_eq_left hs] using hb
  refine ⟨σ,hσ,hboth.mono (fun _ h=>h.1),?_⟩
  have hcost : Tendsto (fun i=>C*(((g i:ℝ)+(n i:ℝ)*(Q i:ℝ)^2)*a.error (Q i)+err i+corr i))
      atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using ((happrox.add hE).add hcorr).const_mul C
  have hdiff : Tendsto (fun i=>expectedSmoothTrace A B W S R (g i) (n i) b d.length (Q i)
      (fun x=>x*ξ x)-firstCorrection G H A (n i) (huangPolynomialTest b (Polynomial.X*p i))/(g i:ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hcost
    filter_upwards [hboth] with i hi
    simpa only [Real.norm_eq_abs] using hi.2
  have hcoeff := ActualMeanCorrection.actual_source_polynomial_correction_second_difference_limit G H A B W D b E g n c hg hc p ξ hξ
    (fun i=>a.jetError (Q i)) (a.jet_tendsto.comp hQgrows) (fun i=>a.jet_error (Q i))
  convert hdiff.add hcoeff using 1
  · funext i
    ring
  · simp

/-- At positive critical density the cusp-ratio hypothesis supplies
eventual positivity of the cusp number. -/
theorem critical_smooth_trace_to_second_difference {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (E : CriticalMeanSource.ActualWeightedExtension G H A b)
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (a : SmoothPolynomialApproximation b (2*E.exponent+2) ξ) :
    ∃ σ : ℝ,0<σ ∧
      (∀ᶠ i : ℕ in atTop,Integrable
        (fun X=>totalSmoothTrace A B W S R (g i) (n i) X b d.length (huangPowerDegree σ (g i))
          (fun x=>x*ξ x)) (wpProbability G (g i) (n i))) ∧
      Tendsto (fun i=>expectedSmoothTrace A B W S R (g i) (n i) b d.length
        (huangPowerDegree σ (g i)) (fun x=>x*ξ x)) atTop
        (𝓝 (c^2/2 * (E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ))) :=
  critical_smooth_trace_to_second_difference_of_eventually_positive_cusps
    G H A B W D S R b d E g n c hg hc0.le hc (sequence_cusps_positive g n c hc0 hc) ξ hξ a

/- Genuine OWN critical smooth-trace expectation assembly with the actual
finite-order characterization. No toSource/original selected coefficient
bridge occurs. Trace/compression/measurability prerequisites retain their
existing explicitly pending source scope; no new license is asserted. -/
theorem critical_smooth_mean_with_approximation {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : CriticalMeanSource.ActualExceptionalRealization G H A b)
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (a : SmoothPolynomialApproximation b (2*V.extension.exponent+2) ξ) :
    ∃ σ : ℝ,0<σ ∧
      (∀ᶠ i : ℕ in atTop,Integrable
        (fun X=>totalSmoothTrace A B W S R (g i) (n i) X b d.length (huangPowerDegree σ (g i))
          (fun x=>x*ξ x)) (wpProbability G (g i) (n i))) ∧
      Tendsto (fun i=>expectedSmoothTrace A B W S R (g i) (n i) b d.length
        (huangPowerDegree σ (g i)) (fun x=>x*ξ x)) atTop
        (𝓝 (c^2/2 * ∫ x : AboveOne,x.val*ξ x.val ∂V.eta)) := by
  rw [← (V.weighted ξ hξ).2]
  exact critical_smooth_trace_to_second_difference G H A B W D S R b d V.extension g n c hg hc0 hc ξ hξ a

end WP.V5.Spectral.NormalSourceMean
