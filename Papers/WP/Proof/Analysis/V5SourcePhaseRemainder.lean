import Papers.WP.Proof.Analysis.V5SourcePhaseIntegral

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

lemma sourceSecondIntegral_remainder (S x : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hx : AnalyticAt ℂ x 0) (hx0 : x 0 = 0) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 0,
      S v.1-S (x v.2)-(v.1-x v.2)*deriv S (x v.2) =
        (v.1-x v.2)^2*sourceSecondIntegral S x v := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hS.eventually_analyticAt
  have hz : Tendsto (fun v : ℂ × ℂ => v.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hxc : ContinuousAt (fun v : ℂ × ℂ => x v.2) 0 :=
    hx.continuousAt.comp (f := fun v : ℂ × ℂ => v.2) continuous_snd.continuousAt
  have hxt : Tendsto (fun v : ℂ × ℂ => x v.2) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.snd_zero,hx0] using hxc.tendsto
  filter_upwards [hz.eventually (Metric.ball_mem_nhds (0:ℂ) (by positivity : 0 < r/4)),
    hxt.eventually (Metric.ball_mem_nhds (0:ℂ) (by positivity : 0 < r/4))] with v hvz hvx
  have hvz' : ‖v.1‖ < r/4 := by simpa only [Metric.mem_ball,dist_zero_right] using hvz
  have hvx' : ‖x v.2‖ < r/4 := by simpa only [Metric.mem_ball,dist_zero_right] using hvx
  apply complex_segment_second_integral S (x v.2) v.1
  intro t ht
  apply hball
  simp only [dist_zero_right]
  have htN : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have hnorm : ‖x v.2+(t:ℂ)*(v.1-x v.2)‖ ≤ ‖x v.2‖+‖v.1‖+‖x v.2‖ := by
    calc
      _ ≤ ‖x v.2‖+‖(t:ℂ)*(v.1-x v.2)‖ := norm_add_le _ _
      _ ≤ ‖x v.2‖+‖v.1-x v.2‖ := by
        gcongr
        exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right htN (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ _ := by linarith [norm_sub_le v.1 (x v.2)]
  linarith

end WP.Analysis.V5
