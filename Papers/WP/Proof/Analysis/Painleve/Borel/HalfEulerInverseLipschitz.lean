import Papers.WP.Proof.Analysis.Painleve.Borel.HalfEulerInverseClosedDisk

/-! The true Euler inverse is linear on disk-algebra functions and has a
uniform Lipschitz bound, including the boundary of the disk. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open scoped Topology

lemma dslope_sub_of_differentiableAt_zero {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) (z : ℂ) :
    dslope (fun w => f w - g w) 0 z = dslope f 0 z - dslope g 0 z := by
  by_cases hz : z = 0
  · subst z
    simp only [dslope_same]
    exact (hf.hasDerivAt.sub hg.hasDerivAt).deriv
  · simp only [dslope_of_ne _ hz, slope_def_module, sub_zero, smul_eq_mul]
    ring

lemma quadraticRadialAverage_sub {K : Set ℂ} (hcv : Convex ℝ K) (h0 : 0 ∈ K)
    {f g : ℂ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {z : ℂ} (hz : z ∈ K) :
    quadraticRadialAverage (fun w => f w - g w) z =
      quadraticRadialAverage f z - quadraticRadialAverage g z := by
  have hfi : IntervalIntegrable (fun t : ℝ => f ((t : ℂ) ^ 2 * z)) volume 0 1 :=
    (hf.comp (by fun_prop) (fun t ht => quadratic_fraction_mem hcv h0 hz ht)).intervalIntegrable_of_Icc zero_le_one
  have hgi : IntervalIntegrable (fun t : ℝ => g ((t : ℂ) ^ 2 * z)) volume 0 1 :=
    (hg.comp (by fun_prop) (fun t ht => quadratic_fraction_mem hcv h0 hz ht)).intervalIntegrable_of_Icc zero_le_one
  exact intervalIntegral.integral_sub hfi hgi

lemma halfEulerInverse_sub_closedBall {ρ : ℝ} (hρ : 0 < ρ)
    {f g : ℂ → ℂ} (hfc : ContinuousOn f (closedBall (0 : ℂ) ρ))
    (hgc : ContinuousOn g (closedBall (0 : ℂ) ρ))
    (hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ))
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) ρ))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    halfEulerInverse (fun w => f w - g w) z = halfEulerInverse f z - halfEulerInverse g z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  have hfd := (hfa 0 h0).differentiableAt
  have hgd := (hga 0 h0).differentiableAt
  have hfs : ContinuousOn (dslope f 0) (closedBall (0 : ℂ) ρ) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) hρ)).mpr ⟨hfc, hfd⟩
  have hgs : ContinuousOn (dslope g 0) (closedBall (0 : ℂ) ρ) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) hρ)).mpr ⟨hgc, hgd⟩
  have he : dslope (fun w => f w - g w) 0 = (fun w => dslope f 0 w - dslope g 0 w) :=
    funext (dslope_sub_of_differentiableAt_zero hfd hgd)
  unfold halfEulerInverse
  rw [he, quadraticRadialAverage_sub (convex_closedBall (0 : ℂ) ρ)
    (ball_subset_closedBall h0) hfs hgs hz]
  ring

theorem halfEulerInverse_lipschitz_closedBall {ρ M : ℝ} (hρ : 0 < ρ)
    {f g : ℂ → ℂ} (hfc : ContinuousOn f (closedBall (0 : ℂ) ρ))
    (hgc : ContinuousOn g (closedBall (0 : ℂ) ρ))
    (hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ))
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) ρ))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖f z - g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖halfEulerInverse f z - halfEulerInverse g z‖ ≤ 6 * M := by
  rw [← halfEulerInverse_sub_closedBall hρ hfc hgc hfa hga hz]
  exact halfEulerInverse_norm_le_closedBall hρ (hfc.sub hgc) (hfa.sub hga) hbound hz

end WP.Analysis.PainleveBorel
