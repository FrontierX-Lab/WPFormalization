import Papers.WP.Proof.HigherOrder.V5ActualRealMomentComparison

/-! The actual leading-error comparison plus a genuine fixed Cauchy circle
retains the factor |u| at zero. This is the small-real-tilt step of QL2. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP WP.Analysis Set

theorem actual_small_moment_difference (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (E : ℝ) (hE : 0 < E) (hh : 0 < (complexity g p:ℝ)) (hsmall : 2*E ≤ (complexity g p:ℝ))
    (hrel : ∀ y ∈ Ico (0:ℝ) xCritical, |markedLeadingError P g p y| ≤ E/(complexity g p:ℝ))
    (x μ σ R C D : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hR : 32 ≤ R) (hC : 0 < C) (hD : 0 < D) (L A : ℂ → ℂ)
    (hLa : AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hAa : AnalyticOnNhd ℂ A (Metric.ball 0 R))
    (hL0 : L 0=0) (hA0 : A 0=1)
    (hbL : ∀ z : ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hbA : ∀ z : ℂ, ‖z‖ < R → ‖A z‖ ≤ D)
    (htrace : ∀ v : ℝ, |v| < R →
      x*Real.exp (v/σ) ∈ Ioo (0:ℝ) xCritical ∧
      Complex.exp (L (v:ℂ))*A (v:ℂ)=(modelMoment g p x μ σ v:ℂ))
    (u : ℝ) (hu : |u| ≤ 1/2) :
    |momentSeries P g p x μ σ u-modelMoment g p x μ σ u| ≤
      8*(D*Real.exp (256*C))*Real.sqrt (E/(complexity g p:ℝ))*|u| := by
  let M : ℂ → ℂ := fun z => Complex.exp (L z)*A z
  let F : ℂ → ℂ := realCenteredMarkedGenerating P g p x μ σ
  let G : ℝ := D*Real.exp (256*C)
  have hG : 0 < G := by dsimp [G]; positivity
  have hMa : AnalyticOnNhd ℂ M (Metric.ball 0 16) := by
    intro z hz
    have hn : ‖z‖ < R := (show ‖z‖<16 by simpa only [Metric.mem_ball,dist_zero_right] using hz).trans_le (by linarith)
    exact (hLa z (by simpa only [Metric.mem_ball,dist_zero_right] using hn)).cexp.mul
      (hAa z (by simpa only [Metric.mem_ball,dist_zero_right] using hn))
  have hMb : ∀ z : ℂ, ‖z‖ < 16 → ‖M z‖ ≤ G := by
    intro z hz
    have hzR : ‖z‖ < R := hz.trans_le (by linarith)
    have hexp : ‖Complex.exp (L z)‖ ≤ Real.exp (256*C) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hl := (Complex.re_le_norm (L z)).trans (hbL z hzR)
      have hsquare : ‖z‖^2 ≤ 256 := by nlinarith [norm_nonneg z]
      nlinarith [mul_le_mul_of_nonneg_left hsquare hC.le]
    change ‖Complex.exp (L z)*A z‖ ≤ D*Real.exp (256*C)
    rw [norm_mul]
    exact (mul_le_mul hexp (hbA z hzR) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have htilt : ∀ z : ℂ, ‖z‖ < 16 → x*Real.exp (z.re/σ) ∈ Ico (0:ℝ) xCritical := by
    intro z hz
    have ht := (htrace z.re ((Complex.abs_re_le_norm z).trans_lt (hz.trans_le (by linarith)))).1
    exact ⟨ht.1.le,ht.2⟩
  have hMtrace : ∀ v : ℝ, |v| < 16 → M (v:ℂ) =
      ((Real.exp (-μ*v/σ)*markedModel g p (inverseY (x*Real.exp (v/σ)))/
        markedModel g p (inverseY x):ℝ):ℂ) := by
    intro v hv
    exact (htrace v (hv.trans_le (by linarith))).2
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 16) :=
    realCenteredMarkedGenerating_analytic_disk P g p x μ σ 16 hx.1.le (fun z hz => (htilt z hz).2)
  have hbd : ∀ z : ℂ, ‖z‖ ≤ 3/2 → ‖F z-M z‖ ≤ 4*Real.sqrt (E/(complexity g p:ℝ))*G := by
    intro z hz
    exact marked_leading_slit_comparison P g p hp hs E hE hh hsmall hrel x μ σ 1 G
      ⟨hx.1.le,hx.2⟩ (by norm_num) hG M (by simpa only [mul_one] using hMa)
      (by simpa only [mul_one] using hMb) (by simpa only [mul_one] using htilt)
      (by simpa only [mul_one] using hMtrace) z (by simpa only [mul_one] using hz)
  have hdiff : DifferentiableOn ℂ (fun z => F z-M z) (Metric.closedBall 0 1) := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hz16 : z ∈ Metric.ball (0:ℂ) 16 := by simpa only [Metric.mem_ball,dist_zero_right] using (by linarith : ‖z‖<16)
    exact ((hFa z hz16).differentiableAt.sub (hMa z hz16).differentiableAt).differentiableWithinAt
  have hsphere : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖F z-M z‖ ≤ 4*Real.sqrt (E/(complexity g p:ℝ))*G := by
    intro z hz
    have hn : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    exact hbd z (by rw [hn]; norm_num)
  have hF0 : F 0=1 := by
    have he := realCenteredMarkedGenerating_real P g p hs x μ σ 0 ⟨hx.1.le,hx.2⟩
      (by simpa only [zero_div,Real.exp_zero,mul_one] using (show x∈Ico (0:ℝ) xCritical from ⟨hx.1.le,hx.2⟩))
    simpa only [F,mul_zero,zero_div,neg_zero,Real.exp_zero,mul_one,one_mul,
      div_self (markedF_positive_cusp_weight P g p hp hs x ⟨hx.1.le,hx.2⟩).ne',Complex.ofReal_one,Complex.ofReal_zero] using he
  have hM0 : M 0=1 := by simp only [M,hL0,hA0,Complex.exp_zero,mul_one]
  have he := analytic_value_sub_zero_norm_bound (fun z => F z-M z) 1
    (4*Real.sqrt (E/(complexity g p:ℝ))*G) (by norm_num) (by positivity)
    hdiff hsphere (u:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu)
  have huR : |u| < R := hu.trans_lt (by linarith)
  have huTrace := htrace u huR
  rw [hF0,hM0,sub_self,sub_zero] at he
  dsimp only [F,M] at he
  rw [momentSeries_complex_trace P g p hs x μ σ u hx huTrace.1,
    huTrace.2,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at he
  exact he.trans_eq (by dsimp only [G]; ring)

end WP.V5.Stage1.CoefficientCLT
