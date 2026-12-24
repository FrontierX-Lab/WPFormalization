import Papers.WP.Proof.HigherOrder.V5GaussianLinearGeometryBounds

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The literal source normalizer and its actual joint inverse have the
precise common outer4r/inner2r domains required by the Gaussian source. -/
lemma gaussian_complete_morse_geometry (a b : ℝ) (V₀ : Set ℂ) (hV₀ : IsOpen V₀)
    (hcover₀ : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ V₀) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (A : ℂ × ℂ → ℂ) (hA : AnalyticOnNhd ℂ A (V₀ ×ˢ Metric.ball 0 R₀))
    (hjet : ∀ Y ∈ V₀, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ Y ∈ Icc a b, (Y:ℂ) ∈ V) ∧ V ⊆ V₀ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ U : ℂ × ℂ → ℂ,
        (∀ Y ∈ V, ∀ u : ℂ, ‖u‖ < 4*r → u ∈ Metric.ball (0:ℂ) R₀) ∧
        AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ (gaussianSecondQuotient A) (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ (gaussianNormalizingW A) (V ×ˢ Metric.ball 0 (4*r)) ∧
        AnalyticOnNhd ℂ U (V ×ˢ Metric.ball 0 (4*r)) ∧
        (∀ Y ∈ V, U (Y,0)=0 ∧ deriv (fun w : ℂ => U (Y,w)) 0=1 ∧
          gaussianNormalizingW A (Y,0)=0 ∧
          deriv (fun u : ℂ => gaussianNormalizingW A (Y,u)) 0=1) ∧
        ∀ Y ∈ V, ∀ w : ℂ, ‖w‖ < 2*r →
          ‖U (Y,w)‖ < 4*r ∧ ‖gaussianNormalizingW A (Y,w)‖ < 4*r ∧
          gaussianNormalizingW A (Y,U (Y,w))=w ∧
          U (Y,gaussianNormalizingW A (Y,w))=w ∧ A (Y,U (Y,w))=-w^2/2 := by
  obtain ⟨G,hG,_hGconv,hcoverG,hGV₀,RG,hRG,hGball,hWA,hWaxis,hWsquare⟩ :=
    gaussian_normalizer_common_domain a b V₀ hV₀ hcover₀ R₀ hR₀ A hA hjet
  let W : ℂ × ℂ → ℂ := gaussianNormalizingW A
  obtain ⟨V₁,hV₁,_hV₁conv,hcover₁,hV₁G,ρ,hρ,U,hUA,hUaxis,hUeq⟩ :=
    gaussian_compact_joint_inverse a b G hG hcoverG RG hRG W hWA hWaxis
  let R : ℝ := min ρ RG
  have hR : 0 < R := lt_min hρ hRG
  have hbρ : Metric.ball (0:ℂ) R ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_left _ _)
  have hbRG : Metric.ball (0:ℂ) R ⊆ Metric.ball 0 RG := Metric.ball_subset_ball (min_le_right _ _)
  have hWA₁ : AnalyticOnNhd ℂ W (V₁ ×ˢ Metric.ball 0 R) := by
    intro v hv;exact hWA v ⟨hV₁G hv.1,hbRG hv.2⟩
  have hUA₁ : AnalyticOnNhd ℂ U (V₁ ×ˢ Metric.ball 0 R) := hUA.mono (prod_mono Subset.rfl hbρ)
  obtain ⟨V,hV,hconv,hcoverV,hVV₁,s,hs,hlinear⟩ := gaussian_compact_pair_linear_bounds
    a b V₁ hV₁ hcover₁ R hR W U hWA₁ hUA₁
    (fun Y hY => ⟨(hWaxis Y (hV₁G hY)).1,(hWaxis Y (hV₁G hY)).2,
      (hUaxis Y hY).1,(hUaxis Y hY).2⟩)
  let r : ℝ := s/8
  have hr : 0 < r := by dsimp only [r];positivity
  have h4s : 4*r < s := by dsimp only [r];linarith only [hs]
  have hVsub (Y : ℂ) (hY : Y ∈ V) : Y ∈ V₀ := hGV₀ (hV₁G (hVV₁ hY))
  have houter (Y u : ℂ) (hY : Y ∈ V) (hu : ‖u‖ < 4*r) :
      u ∈ Metric.ball (0:ℂ) R :=
    (hlinear Y hY u (by simpa only [Metric.mem_ball,dist_zero_right] using hu.trans h4s)).1
  have hsource (Y u : ℂ) (hY : Y ∈ V) (hu : ‖u‖ < 4*r) :
      u ∈ Metric.ball (0:ℂ) R₀ := hGball Y (hV₁G (hVV₁ hY)) u (hbRG (houter Y u hY hu))
  have hAsub : V ×ˢ Metric.ball (0:ℂ) (4*r) ⊆ V₀ ×ˢ Metric.ball 0 R₀ := by
    intro v hv
    exact ⟨hVsub v.1 hv.1,hsource v.1 v.2 hv.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)⟩
  refine ⟨V,hV,hconv,hcoverV,hVsub,r,hr,U,(fun Y hY u hu => hsource Y u hY hu),hA.mono hAsub,
    (gaussian_second_quotient_analytic V₀ hV₀ R₀ hR₀ A hA hjet).mono hAsub,?_,?_,?_,?_⟩
  · intro v hv
    exact hWA₁ v ⟨hVV₁ hv.1,houter v.1 v.2 hv.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)⟩
  · intro v hv
    exact hUA₁ v ⟨hVV₁ hv.1,houter v.1 v.2 hv.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)⟩
  · intro Y hY
    exact ⟨(hUaxis Y (hVV₁ hY)).1,(hUaxis Y (hVV₁ hY)).2,
      (hWaxis Y (hV₁G (hVV₁ hY))).1,(hWaxis Y (hV₁G (hVV₁ hY))).2⟩
  · intro Y hY w hw
    have hw4 : ‖w‖ < 4*r := hw.trans (by linarith only [hr])
    have hp := hlinear Y hY w (by simpa only [Metric.mem_ball,dist_zero_right] using hw4.trans h4s)
    have hi := hUeq Y (hVV₁ hY) w (hbρ hp.1)
    have hUn : ‖U (Y,w)‖ < 4*r := lt_of_le_of_lt hp.2.2 (by linarith only [hw])
    have hWn : ‖W (Y,w)‖ < 4*r := lt_of_le_of_lt hp.2.1 (by linarith only [hw])
    refine ⟨hUn,hWn,hi.1,hi.2.1,?_⟩
    have hsquare := hWsquare Y (hV₁G (hVV₁ hY)) (U (Y,w)) hi.2.2
    change (W (Y,U (Y,w)))^2=-2*A (Y,U (Y,w)) at hsquare
    rw [hi.1] at hsquare
    linear_combination hsquare/2

end WP.HigherOrder.V5
