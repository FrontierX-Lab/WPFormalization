import Papers.WP.Proof.HigherOrder.V5NormalizedMorseDomain
import Papers.WP.Proof.Volumes.CriticalGaussianAmplitudes

/-! The same critical coordinate data and literal marked coefficients give a
single-factorial amplitude family. The geometric critical chart and its
normalization are retained; no actual extraction error is assumed. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma critical_model_amplitudes_gevrey_one (d : CriticalGaussianCoordinateData)
    (P : PsiTheory) (p : ℕ) (_hp : 1 ≤ p)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω)
    (hC0 : 0 < C0) (hB : 0 < B) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hrest : ∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → f j (Y : ℂ) =
      (HigherOrder.markedCoefficient P p j Y : ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C0 * B^j * (j.factorial : ℝ)) :
    ∃ (Q : ℂ → ℂ) (ρ C : ℝ), AnalyticAt ℂ Q 0 ∧ Q 0 = 1 ∧
      (∀ᶠ δ : ℝ in 𝓝 0, 0 < δ → Q (δ : ℂ) = (WP.Theta (y₀ - δ) : ℂ)) ∧
      0 < ρ ∧ 0 < C ∧
      (∀ j, AnalyticOnNhd ℂ (d.modelAmplitude Q p f j) (Metric.ball 0 ρ)) ∧
      (∀ j : ℕ, ∀ δ w : ℂ, ‖δ‖ < ρ → ‖w‖ < ρ →
        ‖d.modelAmplitude Q p f j (δ,w)‖ ≤ C * B^j * (j.factorial : ℝ)) ∧
      (∀ δ : ℂ, ‖δ‖ < ρ → d.modelAmplitude Q p f 0 (δ,0) = 1) := by
  obtain ⟨Q,hQ,hQ0,hQphys⟩ := exists_criticalThetaUnit
  let a:ℂ × ℂ→ℂ := fun z=>d.kernel.jointAmplitude Q p d.q (z.1,d.U z)*sndPartial d.U z
  let y:ℂ × ℂ→ℂ := fun z=>(y₀:ℂ)-z.1*d.q (z.1,d.U z)
  obtain ⟨ha,hy⟩ := d.modelAmplitude_geometry Q hQ hQ0 p
  have hy0 : y (0,0)=(y₀:ℂ) := by simp [y]
  obtain ⟨ρ₀,C,hρ₀,hC,hafa,hafb⟩ := analytic_composition_product_gevrey_one a y y₀ ha hy hy0
    Ω hΩ (hcover _ ⟨y₀_pos.le,le_rfl⟩) f C0 B hC0 hB hf hbound
  have heq (j:ℕ) : d.modelAmplitude Q p f j=(fun z:ℂ × ℂ=>a z*f j (y z)) := by
    funext z
    dsimp only [CriticalGaussianCoordinateData.modelAmplitude,a,y]
    ring
  have hmoda (j:ℕ) : AnalyticOnNhd ℂ (d.modelAmplitude Q p f j) (Metric.ball 0 ρ₀) := by
    rw [heq]
    exact hafa j
  have h0a : AnalyticAt ℂ (fun δ:ℂ=>d.modelAmplitude Q p f 0 (δ,0)) 0 :=
    (hmoda 0 (0,0) (by change (0:ℂ × ℂ)∈Metric.ball 0 ρ₀;exact Metric.mem_ball_self hρ₀)).comp
      (f:=fun δ:ℂ=>(δ,(0:ℂ))) (analyticAt_id.prod analyticAt_const)
  have hzero : ∀ᶠδ:ℂ in 𝓝 0,d.modelAmplitude Q p f 0 (δ,0)=1 := by
    apply complex_germ_identity_of_real_right _ _ h0a analyticAt_const
    have hc : Tendsto (fun δ:ℝ=>(δ:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto
    have hca : Tendsto (fun δ:ℝ=>((δ:ℂ),(0:ℂ))) (𝓝 0) (𝓝 ((0,0):ℂ × ℂ)) :=
      Complex.continuous_ofReal.continuousAt.prodMk continuous_const.continuousAt |>.tendsto
    filter_upwards [d.kernel.physical,hc.eventually d.U_axis,hc.eventually d.q_axis,
      hc.eventually d.U_axis_deriv,hca.eventually d.U_analytic.eventually_analyticAt,
      hc.eventually (d.kernel.jointAmplitude_axis Q hQ hQ0 p d.q d.q_axis)]
      with δ hphys hU0 hq0 hD hUδ hAmp hδ
    have hY : y₀-δ∈Icc (0:ℝ) y₀ := ⟨by linarith [(hphys hδ).1],by linarith⟩
    have hf0 : f 0 ((y₀:ℂ)-(δ:ℂ))=1 := by
      rw [←Complex.ofReal_sub,(hrest 0 _ hY),HigherOrder.markedCoefficient_zero]
      rfl
    change d.modelAmplitude Q p f 0 ((δ:ℂ),0)=1
    rw [CriticalGaussianCoordinateData.modelAmplitude,hU0,hq0,mul_one,hf0,hAmp,
      sndPartial_eq_deriv d.U ((δ:ℂ),0) hUδ,hD]
    ring
  obtain ⟨ρ₁,hρ₁,hzball⟩ := Metric.eventually_nhds_iff.mp hzero
  let ρ:ℝ := min ρ₀ ρ₁
  have hρ:0<ρ := lt_min hρ₀ hρ₁
  have hρ0:ρ≤ρ₀ := min_le_left _ _
  have hρ1:ρ≤ρ₁ := min_le_right _ _
  refine ⟨Q,ρ,C,hQ,hQ0,hQphys,hρ,hC,?_,?_,?_⟩
  · intro j z hz
    exact hmoda j z (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le hρ0))
  · intro j δ w hδ hw
    rw [heq]
    apply hafb
    simpa only [Prod.norm_def,max_lt_iff] using And.intro (hδ.trans_le hρ0) (hw.trans_le hρ0)
  · intro δ hδ
    exact hzball (by simpa only [dist_zero_right] using hδ.trans_le hρ1)
end WP.Analysis.V5
