import Papers.WP.Proof.Analysis.Painleve.Borel.HalfEulerInverse

/-! Boundary continuity and the closed-disk norm estimate needed to use the
actual Euler inverse on the Banach space of disk-algebra functions. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open scoped Topology

lemma quadraticRadialAverage_continuousOn {K : Set ℂ} (hcv : Convex ℝ K)
    (h0 : 0 ∈ K) {f : ℂ → ℂ} (hf : ContinuousOn f K) :
    ContinuousOn (quadraticRadialAverage f) K := by
  let c : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hcmem (t : ℝ) : c t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hF : Continuous (fun x : K × ℝ => f (((c x.2 : ℝ) : ℂ) ^ 2 * (x.1 : ℂ))) := by
    exact hf.comp_continuous (by fun_prop)
      (fun x => quadratic_fraction_mem hcv h0 x.1.property (hcmem x.2))
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : K) (t : ℝ) => f (((c t : ℝ) : ℂ) ^ 2 * (x : ℂ)))
    (μ := volume) hF (0 : ℝ) 1
  rw [continuousOn_iff_continuous_domRestrict]
  convert hI using 1
  funext x
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have he : c t = t := by simp only [c, min_eq_right ht'.2, max_eq_right ht'.1]
  simp only [he]

lemma halfEulerInverse_continuousOn_closedBall {ρ : ℝ} (hρ : 0 < ρ)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) ρ))
    (ha : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ)) :
    ContinuousOn (halfEulerInverse f) (closedBall (0 : ℂ) ρ) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  have hd : ContinuousOn (dslope f 0) (closedBall (0 : ℂ) ρ) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) hρ)).mpr
      ⟨hf, (ha 0 h0).differentiableAt⟩
  have hI := quadraticRadialAverage_continuousOn (convex_closedBall (0 : ℂ) ρ)
    (ball_subset_closedBall h0) hd
  exact continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul hI)

theorem halfEulerInverse_norm_le_closedBall {ρ M : ℝ} (hρ : 0 < ρ)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) ρ))
    (ha : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) : ‖halfEulerInverse f z‖ ≤ 6 * M := by
  have h : ∀ w ∈ ball (0 : ℂ) ρ, ‖halfEulerInverse f w‖ ≤ 6 * M :=
    fun w hw => halfEulerInverse_norm_le hρ ha (fun v hv => hbound v (ball_subset_closedBall hv)) hw
  apply le_on_closure h
  · simpa only [closure_ball (0 : ℂ) hρ.ne'] using
      (halfEulerInverse_continuousOn_closedBall hρ hf ha).norm
  · exact continuousOn_const
  · simpa only [closure_ball (0 : ℂ) hρ.ne'] using hz

end WP.Analysis.PainleveBorel
