import Papers.WP.Proof.HigherOrder.V5CriticalAmplitudes
import Papers.WP.Proof.Volumes.CriticalGaussianModel

/-! The original critical Gaussian coefficients share one complex parameter
disk and one factorial. The given marked family and original coordinate data
are unchanged. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis.V5
lemma critical_gaussian_model_coefficient_family_gevrey_one
    (d:CriticalGaussianCoordinateData) (P:PsiTheory) (p:ℕ) (hp:1 ≤ p)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω)
    (hC0 : 0 < C0) (hB : 0 < B) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hrest : ∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → f j (Y : ℂ) =
      (HigherOrder.markedCoefficient P p j Y : ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C0 * B^j * (j.factorial : ℝ)) :
    ∃ (Q:ℂ → ℂ) (ρ C:ℝ),
      AnalyticAt ℂ Q 0 ∧ Q 0=1 ∧
      (∀ᶠδ:ℝ in 𝓝 0,0<δ → Q (δ:ℂ)=(WP.Theta (y₀-δ):ℂ)) ∧
      0<ρ ∧ 0<C ∧
      (∀δ:ℂ,‖δ‖<ρ → ∀s,DifferentiableOn ℂ
        (fun u:ℂ=>d.modelAmplitude Q p f s (δ,u)) (Metric.closedBall 0 ρ)) ∧
      (∀(s:ℕ) (δ u:ℂ),‖δ‖<ρ → ‖u‖ ≤ ρ →
        ‖d.modelAmplitude Q p f s (δ,u)‖ ≤ C*B^s*(s.factorial:ℝ)) ∧
      (∀j,AnalyticOnNhd ℂ (fun δ:ℂ=>gaussianModelCoefficient
        (fun s u=>d.modelAmplitude Q p f s (δ,u)) j) (Metric.ball 0 ρ)) ∧
      (∀(j:ℕ) (δ:ℂ),‖δ‖<ρ → ‖gaussianModelCoefficient
        (fun s u=>d.modelAmplitude Q p f s (δ,u)) j‖ ≤ C*(2*max B (2/ρ^2))^j*(j.factorial:ℝ)) ∧
      ∀δ:ℂ,‖δ‖<ρ → gaussianModelCoefficient (fun s u=>d.modelAmplitude Q p f s (δ,u)) 0=1 := by
  obtain ⟨Q,ρ₀,C,hQ,hQ0,hQphys,hρ₀,hC,hmodel,hbound',hzero⟩ :=
    critical_model_amplitudes_gevrey_one d P p hp Ω f C0 B hΩ hcover hC0 hB hf hrest hbound
  let ρ:ℝ:=ρ₀/2
  have hρ:0<ρ:=half_pos hρ₀
  have hρlt:ρ<ρ₀:=by dsimp[ρ];linarith
  have hpoint (δ u:ℂ)(hδ:‖δ‖<ρ)(hu:‖u‖ ≤ ρ):
      ((δ,u):ℂ × ℂ) ∈ Metric.ball 0 ρ₀ := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨hδ.trans hρlt,hu.trans_lt hρlt⟩
  have hDiff (δ:ℂ)(hδ:‖δ‖<ρ)(s:ℕ):DifferentiableOn ℂ
      (fun u:ℂ=>d.modelAmplitude Q p f s (δ,u)) (Metric.closedBall 0 ρ) := by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    exact (hmodel s (δ,u) (hpoint δ u hδ hu)).curry_right.differentiableAt.differentiableWithinAt
  have hBd(s:ℕ)(δ u:ℂ)(hδ:‖δ‖<ρ)(hu:‖u‖ ≤ ρ):
      ‖d.modelAmplitude Q p f s (δ,u)‖ ≤ C*B^s*(s.factorial:ℝ) :=
    hbound' s δ u (hδ.trans hρlt) (hu.trans_lt hρlt)
  refine ⟨Q,ρ,C,hQ,hQ0,hQphys,hρ,hC,hDiff,hBd,?_,?_,?_⟩
  · intro j δ hδ
    have hd:‖δ‖<ρ:=by simpa only [Metric.mem_ball,dist_zero_right] using hδ
    exact gaussian_model_coefficient_parameter_analyticAt (fun s=>d.modelAmplitude Q p f s) δ j
      (fun s=>hmodel s (δ,0) (hpoint δ 0 hd (by simpa using hρ.le)))
  · intro j δ hδ
    exact gaussian_model_coefficients_gevrey_one _ C B ρ hC.le hB.le hρ (hDiff δ hδ)
      (fun s u hu=>hBd s δ u hδ (by simpa only [Metric.mem_sphere,dist_zero_right] using le_of_eq hu)) j
  · intro δ hδ
    simpa [gaussianModelCoefficient,WP.coeff] using hzero δ (hδ.trans hρlt)
end WP.Analysis.V5
