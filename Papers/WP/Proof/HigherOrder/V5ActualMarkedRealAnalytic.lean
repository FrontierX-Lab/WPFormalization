import Papers.WP.Proof.HigherOrder.V5ActualCanonicalTwoSidedTrace
import Papers.WP.Proof.Analysis.V5RealAnalyticIntegralGerm
import Papers.WP.Proof.HigherOrder.V5TransportQuotient

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory PowerSeries WP.Analysis
open scoped Topology

lemma actual_log_marked_real_analytic (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (j : ℕ) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    AnalyticAt ℝ (logarithmicMarkedCoefficient P p j) Y := by
  by_cases hj : j=0
  · subst j
    have he : logarithmicMarkedCoefficient P p 0 = (fun _ : ℝ => 0) := by
      funext v
      simp [logarithmicMarkedCoefficient]
    rw [he]
    exact analyticAt_const
  obtain ⟨V,C,B,hV,hVconv,hcover,hC,hB,hquot⟩ := common_transport_quotient_gevrey_one P p hp
  obtain ⟨Q,hQa,hQr,hQb⟩ := hquot j (by omega)
  let q : ℝ → ℝ := fun v => transportCoefficient P p j v/(A v*r v)
  let qr : ℝ → ℝ := fun v => (Q (v:ℂ)).re
  have hqc : ContinuousOn qr (Icc (0:ℝ) y₀) := by
    intro v hv
    have hc : ContinuousAt (fun t : ℝ => Q (t:ℂ)) v :=
      (hQa _ (hcover v hv)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt
  have hIq : IntervalIntegrable q volume Y y₀ := by
    have hIQ : IntervalIntegrable qr volume Y y₀ :=
      (hqc.mono (uIcc_subset_Icc ⟨hY.1,hY.2.le⟩ ⟨y₀_pos.le,le_rfl⟩)).intervalIntegrable
    apply hIQ.congr_uIoo
    intro v hv
    rw [uIoo_of_le hY.2.le] at hv
    dsimp [qr,q]
    rw [hQr v ⟨hY.1.trans hv.1.le,hv.2⟩,Complex.ofReal_re]
  have hqA : AnalyticAt ℝ q Y := actual_transport_quotient_real_analytic P p hp j Y hY
  have hiA := WP.Analysis.V5.real_analytic_integral_left q Y y₀ hqA hIq
  have he : logarithmicMarkedCoefficient P p j =
      (fun v : ℝ => endpointLogCoefficient p j-∫ t in v..y₀, q t) := by
    funext v
    simp only [logarithmicMarkedCoefficient,ite_eq_right hj,q]
  rw [he]
  exact analyticAt_const.sub hiA

lemma real_series_power_coefficient_analytic (F : ℝ → WP.HigherOrder.Series) (Y : ℝ)
    (hF : ∀ i, AnalyticAt ℝ (fun v => PowerSeries.coeff i (F v)) Y) (m n : ℕ) :
    AnalyticAt ℝ (fun v => PowerSeries.coeff n (F v^m)) Y := by
  induction m generalizing n with
  | zero => simpa only [pow_zero] using (analyticAt_const (v := PowerSeries.coeff n (1:WP.HigherOrder.Series)))
  | succ m ih =>
    simp only [pow_succ,PowerSeries.coeff_mul]
    apply Finset.analyticAt_fun_sum
    intro a ha
    exact (ih a.1).mul (hF a.2)

lemma actual_marked_coefficient_real_analytic (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (j : ℕ) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) : AnalyticAt ℝ (markedCoefficient P p j) Y := by
  unfold markedCoefficient finiteExp
  simp only [PowerSeries.coeff_mk]
  apply Finset.analyticAt_fun_sum
  intro m hm
  apply AnalyticAt.div_const
  apply real_series_power_coefficient_analytic
  intro i
  simpa only [markedLogSeries,PowerSeries.coeff_mk] using actual_log_marked_real_analytic P p hp i Y hY

end WP.HigherOrder.V5
