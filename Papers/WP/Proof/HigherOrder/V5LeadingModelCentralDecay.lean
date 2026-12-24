import Papers.WP.Proof.Analysis.V5QuadraticLogAxisDecay
import Papers.WP.Proof.Volumes.UniformLeadingGaussianCharts
import Papers.WP.Proof.Volumes.LocalComparisonModel

noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma leading_model_central_decay_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g k : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let M := min h (k:ℝ)
      (k:ℝ) = h*Psi x → M₀ ≤ M →
      ∃ J : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k 0 x (2*c*Real.sqrt M) J ∧
        ∀ t : ℝ, |t| ≤ c*Real.sqrt M →
          ‖J ((t:ℂ)*Complex.I)‖ ≤ C*Real.exp (-t^2/4) := by
  obtain ⟨ρ,C,D,hρ,hC,hD,hcharts⟩ := uniform_actual_leading_gaussian_charts P p hp
  let c : ℝ := min (ρ/8) (ρ/(32*C))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc8 : c ≤ ρ/8 := min_le_left _ _
  have hcC : 32*C*c ≤ ρ := by
    have he : c ≤ ρ/(32*C) := min_le_right _ _
    have ht := (le_div_iff₀ (by positivity : (0:ℝ) < 32*C)).mp he
    nlinarith
  refine ⟨c,D,1,hc,hD,by norm_num,?_⟩
  intro g k hs x hx
  dsimp only
  let h : ℝ := complexity g p
  let M : ℝ := min h (k:ℝ)
  intro hk hM
  have hMp : 0 < M := by dsimp [M];linarith
  have hh : 0 < h := hMp.trans_le (min_le_left _ _)
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMp
  have hMe : min h (h*Psi x) = M := by rw [←hk]
  obtain ⟨hchart,_hperiod⟩ := hcharts g hs hh x hx (by rw [hMe];exact hMp)
  rw [hMe] at hchart
  obtain ⟨L,A,hLa,hL0,hL1,hL2,hLb,hAa,_hA0,hAb,htrace⟩ := hchart
  let J : ℂ → ℂ := fun w => Complex.exp (L w)*A w
  have hrad : 2*c*Real.sqrt M < ρ*Real.sqrt M := by nlinarith
  refine ⟨J,⟨?_,?_⟩,?_⟩
  · intro z hz
    have hzr : z ∈ Metric.ball (0:ℂ) (ρ*Real.sqrt M) :=
      (Metric.ball_subset_ball hrad.le) hz
    exact (hLa z hzr).cexp.mul (hAa z hzr)
  · intro u hu
    have huR : |u| < ρ*Real.sqrt M := hu.trans hrad
    have he := htrace u huR
    refine ⟨he.1,?_⟩
    dsimp only [J]
    rw [he.2]
    unfold localFiniteMarkedTrace
    simp only [realFiniteMarkedFactor,zero_add,Finset.sum_range_one,markedCoefficient_zero,pow_zero,
      div_one,mul_one]
    have hkc : (k:ℂ) = ((h*Psi x:ℝ):ℂ) := by exact_mod_cast hk
    rw [hkc]
  · intro t ht
    have htR : |t| ≤ (ρ*Real.sqrt M)/4 := by nlinarith
    have htC : 16*C*|t| ≤ ρ*Real.sqrt M := by
      have he := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 16*C)
      have hc' := mul_le_mul_of_nonneg_right hcC hsqrt.le
      nlinarith
    have hdecay := Analysis.V5.quadratic_log_axis_decay L (ρ*Real.sqrt M) C
      (mul_pos hρ hsqrt) hC hLa hL0 hL1 hL2 hLb t htR htC
    have htn : ‖(t:ℂ)*Complex.I‖ < ρ*Real.sqrt M := by
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      nlinarith
    dsimp only [J]
    rw [norm_mul]
    exact (mul_le_mul hdecay (hAb _ htn) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

end WP.HigherOrder.V5
