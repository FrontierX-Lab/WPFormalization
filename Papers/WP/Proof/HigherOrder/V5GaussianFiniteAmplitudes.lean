import Papers.WP.Proof.HigherOrder.V5ActualJointGaussianPrelude
import Papers.WP.Proof.HigherOrder.V5FixedMorseExtraction

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

def gaussianFinitePremorseAmplitude {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (L : ℕ → ℂ → ℂ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (h : ℝ) (J : ℕ) (Y u : ℂ) : ℂ :=
  ∑ s ∈ Finset.range (J+1), (h:ℂ)⁻¹^s*gaussianPremorseAmplitude L D s (Y,u)

lemma gaussian_premorse_amplitude_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω) (s : ℕ) :
    AnalyticOnNhd ℂ (gaussianPremorseAmplitude L D s) (D.domain ×ˢ Metric.ball 0 (4*D.radius)) := by
  intro v hv
  let J : ℂ × ℂ → ℂ := fun v => gaussianTiltedParameter D.q v
  have hJa : AnalyticAt ℂ J v :=
    analyticAt_const.sub ((analyticAt_const.sub analyticAt_fst).mul (D.q_analytic v hv))
  have hvn : ‖v.2‖ < 4*D.radius := by simpa only [Metric.mem_ball,dist_zero_right] using hv.2
  have hJΩ : J v ∈ Ω := (D.fold_equation v.1 hv.1 v.2 hvn).2.2.2.1
  exact (D.ratio_analytic v hv).mul ((hL s (J v) hJΩ).comp (f := J) (x := v) hJa)

lemma gaussian_finite_premorse_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω) (h : ℝ) (J : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) :
    AnalyticOnNhd ℂ (gaussianFinitePremorseAmplitude L D h J Y) (Metric.ball 0 (4*D.radius)) := by
  intro u hu
  apply Finset.analyticAt_fun_sum
  intro s _hs
  exact analyticAt_const.mul ((gaussian_premorse_amplitude_analytic p Ω U S Bc Yc ν D L hL s (Y,u) ⟨hY,hu⟩).curry_right)

lemma gaussian_finite_transformed_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) (h : ℝ) (J : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) :
    AnalyticOnNhd ℂ (fun u => finiteGaussianAmplitude L D h J Y u) (Metric.ball 0 (2*D.radius)) := by
  intro u hu
  apply Finset.analyticAt_fun_sum
  intro s _hs
  exact analyticAt_const.mul (hT s (Y,u) ⟨hY,hu⟩).curry_right

lemma gaussian_finite_amplitude_transform (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (h : ℝ) (J : ℕ) (Y w : ℂ) :
    gaussianFinitePremorseAmplitude L D h J Y (D.morseInverse (Y,w))*
      deriv (fun w : ℂ => D.morseInverse (Y,w)) w=finiteGaussianAmplitude L D h J Y w := by
  unfold gaussianFinitePremorseAmplitude finiteGaussianAmplitude
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _hs
  dsimp only [gaussianTransformedAmplitude]
  ring

lemma gaussian_finite_sum_eq_morse (a : ℕ → ℂ → ℂ) (h : ℝ) (J : ℕ) (z : ℂ) :
    (∑ s ∈ Finset.range (J+1),(h:ℂ)⁻¹^s*a s z)=finiteMorseAmplitude a h J z := by
  simp only [finiteMorseAmplitude,div_eq_mul_inv,inv_pow,mul_comm]

lemma gaussian_transformed_bound_of_raw (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (s : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) (2*D.radius)) :
    ‖gaussianTransformedAmplitude L D s (Y,w)‖ ≤ C*B^s*(s.factorial:ℝ) := by
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ C*B^s*(s.factorial:ℝ) by positivity)).mp
  exact (gaussian_transformed_norm_le_raw p Ω U S Bc Yc ν D L s Y hY w hw).trans (hraw s)

lemma gaussian_finite_amplitude_norm_bound (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (h : ℝ) (hh : 0 < h) (J : ℕ) (hwindow : B*((J:ℝ)+1)/h ≤ 1/2)
    (Y : ℂ) (hY : Y ∈ D.domain) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) (2*D.radius)) :
    ‖finiteGaussianAmplitude L D h J Y w‖ ≤ 2*C := by
  change ‖∑ s ∈ Finset.range (J+1), (h:ℂ)⁻¹^s*
    (fun s w => gaussianTransformedAmplitude L D s (Y,w)) s w‖ ≤ 2*C
  rw [gaussian_finite_sum_eq_morse (fun s w => gaussianTransformedAmplitude L D s (Y,w)) h J w]
  exact finiteMorseAmplitude_gevrey_one_norm_bound _ C B h J w hC hB hh
    (fun s _hs => gaussian_transformed_bound_of_raw p Ω U S Bc Yc ν D L C B hC hB hraw s Y hY w hw) hwindow

lemma gaussian_interval_integrable_of_analytic (f : ℂ → ℂ) (R τ : ℝ) (hτ : 0 < τ) (hτR : τ < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) :
    IntervalIntegrable (fun u : ℝ => f (u:ℂ)) volume (-τ) τ := by
  have hm : MapsTo (fun u : ℝ => (u:ℂ)) (Icc (-τ) τ) (Metric.ball 0 R) := by
    intro u hu
    have hn : |u| ≤ τ := abs_le.mpr ⟨by linarith only [hu.1],hu.2⟩
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hn.trans_lt hτR
  exact (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hm).intervalIntegrable_of_Icc (by linarith only [hτ])

end WP.HigherOrder.V5
