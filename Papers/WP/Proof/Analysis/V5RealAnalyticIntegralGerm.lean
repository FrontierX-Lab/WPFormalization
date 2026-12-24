import Papers.WP.Proof.Analysis.RealAnalyticComplexGerm
import Papers.WP.Proof.Analysis.RealAnalyticTrace
import Papers.WP.Proof.Analysis.ComplexPrimitiveGluing

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.Analysis.V5
open Set Filter MeasureTheory
open scoped Topology

lemma real_analytic_local_primitive (q : ℝ → ℝ) (x : ℝ) (hq : AnalyticAt ℝ q x) :
    AnalyticAt ℝ (fun Y => ∫ t in x..Y, q t) x ∧
      ∀ᶠ Y : ℝ in 𝓝 x, IntervalIntegrable q volume x Y := by
  obtain ⟨Q,hQ,hQr⟩ := realAnalyticAt_complex_germ q x hq
  obtain ⟨ra,hra,hQa⟩ := Metric.eventually_nhds_iff.mp hQ.eventually_analyticAt
  obtain ⟨rt,hrt,hQt⟩ := Metric.eventually_nhds_iff.mp hQr
  let r := min ra rt/4
  have hr : 0 < r := by dsimp [r];positivity
  have hrra : 2*r < ra := by dsimp [r];linarith [min_le_left ra rt]
  have hrrt : r < rt := by dsimp [r];linarith [min_le_right ra rt]
  let Ω := Metric.ball (x:ℂ) (2*r)
  have hQaΩ : AnalyticOnNhd ℂ Q Ω := by
    intro z hz
    apply hQa
    exact (Metric.mem_ball.mp hz).trans hrra
  let clamp : ℝ → ℝ := fun Y => max (x-r) (min Y (x+r))
  have hclamp : ∀ Y, clamp Y ∈ Icc (x-r) (x+r) := by
    intro Y
    dsimp [clamp]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have hQc : Continuous (fun Y : ℝ => Q (clamp Y:ℂ)) := by
    apply continuousOn_univ.mp
    apply hQaΩ.continuousOn.comp
      ((Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.min continuous_const))).continuousOn)
    intro Y hY
    have hc := hclamp Y
    change dist ((clamp Y):ℂ) (x:ℂ) < 2*r
    rw [complex_dist_ofReal_eq_real,Real.dist_eq]
    have hd : |clamp Y-x| ≤ r := abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
    linarith
  let qc : ℝ → ℝ := fun Y => (Q (clamp Y:ℂ)).re
  have hqc : Continuous qc := Complex.continuous_re.comp hQc
  have htrace : ∀ Y ∈ Icc (x-r) (x+r), Q (Y:ℂ) = (q Y:ℂ) := by
    intro Y hY
    apply hQt
    rw [Real.dist_eq]
    have hd : |Y-x| ≤ r := abs_le.mpr ⟨by linarith [hY.1],by linarith [hY.2]⟩
    exact hd.trans_lt hrrt
  have hqcEq : ∀ Y ∈ Icc (x-r) (x+r), qc Y = q Y := by
    intro Y hY
    dsimp [qc,clamp]
    rw [min_eq_left hY.2,max_eq_right hY.1,htrace Y hY,Complex.ofReal_re]
  let f : ℝ → ℝ := fun Y => ∫ t in x..Y, qc t
  have hfd : ∀ Y, HasDerivAt f (qc Y) Y := by
    intro Y
    exact intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable x Y)
      (hqc.stronglyMeasurableAtFilter volume (𝓝 Y)) hqc.continuousAt
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun Y => (hfd Y).continuousAt)
  obtain ⟨G,hGa,hGr⟩ := real_primitive_complex_extension_on_ball (x-r) (x+r) (by linarith) f
    hfc.continuousOn Ω Q hQaΩ (by
      intro Y hY
      have he : Q (Y:ℂ) = (qc Y:ℂ) := (htrace Y ⟨hY.1.le,hY.2.le⟩).trans
        (congrArg Complex.ofReal (hqcEq Y ⟨hY.1.le,hY.2.le⟩)).symm
      rw [he]
      exact (hfd Y).ofReal_comp)
    x (by constructor <;>linarith) r hr (Metric.ball_subset_ball (by linarith))
  have hlocal : ∀ᶠ Y : ℝ in 𝓝 x,
      f Y = (∫ t in x..Y, q t) ∧ IntervalIntegrable q volume x Y ∧ G (Y:ℂ) = (f Y:ℂ) := by
    filter_upwards [Metric.ball_mem_nhds x hr] with Y hY
    have hdist : |Y-x| < r := by simpa only [Metric.mem_ball,Real.dist_eq] using hY
    have hYI : Y ∈ Icc (x-r) (x+r) := by
      have he := abs_lt.mp hdist
      constructor <;>linarith [he.1,he.2]
    have hxI : x ∈ Icc (x-r) (x+r) := by constructor <;>linarith
    have hEq : EqOn qc q (uIcc x Y) := fun t ht => hqcEq t ((uIcc_subset_Icc hxI hYI) ht)
    refine ⟨intervalIntegral.integral_congr hEq,(hqc.intervalIntegrable x Y).congr
      (fun t ht => hEq (uIoc_subset_uIcc ht)),?_⟩
    apply hGr Y hYI
    simpa only [Metric.mem_ball,complex_dist_ofReal_eq_real] using hY
  have hfTrace : (fun Y : ℝ => G (Y:ℂ)) =ᶠ[𝓝 x] (fun Y => (f Y:ℂ)) :=
    hlocal.mono (fun Y hY => hY.2.2)
  have hfa : AnalyticAt ℝ f x := analyticAt_real_of_complex_trace G f x (hGa _ (Metric.mem_ball_self hr)) hfTrace
  refine ⟨hfa.congr (hlocal.mono (fun Y hY => hY.1)),hlocal.mono (fun Y hY => hY.2.1)⟩

lemma real_analytic_integral_left (q : ℝ → ℝ) (x b : ℝ) (hq : AnalyticAt ℝ q x)
    (hint : IntervalIntegrable q volume x b) : AnalyticAt ℝ (fun Y => ∫ t in Y..b, q t) x := by
  obtain ⟨hp,hintlocal⟩ := real_analytic_local_primitive q x hq
  have hmodel : AnalyticAt ℝ (fun Y => (∫ t in x..b, q t)-(∫ t in x..Y, q t)) x :=
    analyticAt_const.sub hp
  apply hmodel.congr
  filter_upwards [hintlocal] with Y hY
  have he := intervalIntegral.integral_add_adjacent_intervals hY.symm hint
  rw [intervalIntegral.integral_symm] at he
  linarith

end WP.Analysis.V5
