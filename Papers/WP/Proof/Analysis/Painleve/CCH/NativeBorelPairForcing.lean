import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelPrimitiveEquation

/-! The actual kernel and forcing of the analytic-pair equation. The fixed anchor segment
stays strictly away from the singular point, so the forcing is analytic through z = 0. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open WP.External.PainleveAnalytic

def nativeBorelPairKernel (w : ℂ) : ℂ := deriv slitBorelH w - 1

def nativeBorelPairForcing (ρ : ℝ) (z : ℂ) : ℂ :=
  nativeBorelLocalForcing (1 - z) -
    complexSegmentIntegral (fun s => nativeBorelPairKernel (s - z) * nativeBorelLocalQ s)
      (1 / 2) (ρ : ℂ)

lemma nativeBorelPairKernel_analytic_unitBall :
    AnalyticOnNhd ℂ nativeBorelPairKernel (ball (0 : ℂ) 1) :=
  (slitBorelH_analytic.deriv.sub analyticOnNhd_const).mono unit_ball_subset_borelSlit

lemma nativeBorelPairKernel_analytic_closedHalfBall :
    AnalyticOnNhd ℂ nativeBorelPairKernel (closedBall (0 : ℂ) (1 / 2)) :=
  nativeBorelPairKernel_analytic_unitBall.mono (closedBall_subset_ball (by norm_num))

lemma nativeBorelPairKernel_exists_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖nativeBorelPairKernel w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    nativeBorelPairKernel_analytic_closedHalfBall.continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun w hw => (hC w hw).trans (le_max_right _ _)⟩

/-- The fixed line segment from 1/2 to the positive cutoff has real coordinates in [ρ,1/2]. -/
lemma nativeBorelPair_segment_real_mem {ρ t : ℝ} (hρ : ρ ≤ 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 / 2 : ℝ) + t * (ρ - 1 / 2) ∈ Icc ρ (1 / 2) := by
  simpa only [smul_eq_mul] using
    (convex_Icc (𝕜 := ℝ) ρ (1 / 2)).add_smul_sub_mem ⟨hρ, le_rfl⟩ ⟨le_rfl, hρ⟩ ht

/-- Analyticity of the fixed-segment anchor integral on the whole disk around zero.
Only the kernel is differentiated with respect to its complex parameter. -/
lemma nativeBorelPairAnchor_analytic {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) :
    AnalyticOnNhd ℂ
      (fun z => complexSegmentIntegral
        (fun s => nativeBorelPairKernel (s - z) * nativeBorelLocalQ s) (1 / 2) (ρ : ℂ))
      (ball (0 : ℂ) (1 / 4)) := by
  let U := ball (0 : ℂ) (1 / 4)
  let S := U ×ˢ Icc (0 : ℝ) 1
  let s : ℝ → ℝ := fun t => 1 / 2 + t * (ρ - 1 / 2)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : s t ∈ Icc ρ (1 / 2) :=
    nativeBorelPair_segment_real_mem hρhalf ht
  let X : ℂ × ℝ → ℂ := fun p => (s p.2 : ℂ) - p.1
  have hX : Continuous X := by dsimp [X, s]; fun_prop
  have hmX : MapsTo X S (ball (0 : ℂ) 1) := by
    intro p hp
    have hpn : ‖p.1‖ < (1 / 4 : ℝ) := by
      simpa only [U, mem_ball, dist_zero_right] using hp.1
    have hsn : ‖(s p.2 : ℂ)‖ ≤ (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ.le.trans (hs p.2 hp.2).1)]
      exact (hs p.2 hp.2).2
    rw [mem_ball, dist_zero_right]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hqmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - (s t : ℂ) ∈ borelSlit := by
    right
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    rw [abs_lt]
    constructor <;> linarith [(hs t ht).1, (hs t ht).2]
  have hcQ : ContinuousOn (fun t => nativeBorelLocalQ (s t : ℂ)) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t => nativeBorelPrimitiveQ (1 - (s t : ℂ))) (Icc (0 : ℝ) 1)
    exact nativeBorelPrimitiveQ_analytic.continuousOn.comp
      (show ContinuousOn (fun t => 1 - (s t : ℂ)) (Icc (0 : ℝ) 1) by dsimp [s]; fun_prop)
      hqmem
  have hcQ' : ContinuousOn (fun p : ℂ × ℝ => nativeBorelLocalQ (s p.2 : ℂ)) S :=
    hcQ.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hcK : ContinuousOn (fun p => nativeBorelPairKernel (X p)) S :=
    nativeBorelPairKernel_analytic_unitBall.continuousOn.comp hX.continuousOn hmX
  have hcK' : ContinuousOn (fun p => deriv nativeBorelPairKernel (X p)) S :=
    nativeBorelPairKernel_analytic_unitBall.deriv.continuousOn.comp hX.continuousOn hmX
  let F : ℂ → ℝ → ℂ := fun z t =>
    nativeBorelPairKernel ((s t : ℂ) - z) * nativeBorelLocalQ (s t : ℂ)
  let D : ℂ → ℝ → ℂ := fun z t =>
    (deriv nativeBorelPairKernel ((s t : ℂ) - z) * (-1)) * nativeBorelLocalQ (s t : ℂ)
  have hcF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S := hcK.mul hcQ'
  have hcD : ContinuousOn (fun p : ℂ × ℝ => D p.1 p.2) S :=
    (hcK'.mul continuousOn_const).mul hcQ'
  have hd (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => F z t) (D z t) z := by
    have hkd : HasDerivAt (fun z => nativeBorelPairKernel ((s t : ℂ) - z))
        (deriv nativeBorelPairKernel ((s t : ℂ) - z) * (-1)) z := by
      simpa only [X, Function.comp_def, id_eq] using
        ((nativeBorelPairKernel_analytic_unitBall _
          (hmX (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_sub (s t : ℂ))
    exact hkd.mul_const (nativeBorelLocalQ (s t : ℂ))
  have hdiff : DifferentiableOn ℂ (fun z => ∫ t : ℝ in 0..1, F z t) U := by
    intro z hz
    exact (hasDerivAt_unitInterval_integral_of_continuousOn
      isOpen_ball hcF hcD hd hz).differentiableAt.differentiableWithinAt
  have he : (fun z => complexSegmentIntegral
        (fun s => nativeBorelPairKernel (s - z) * nativeBorelLocalQ s) (1 / 2) (ρ : ℂ)) =
      (fun z => ((ρ : ℂ) - 1 / 2) * ∫ t : ℝ in 0..1, F z t) := by
    funext z
    unfold complexSegmentIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F, s]
    push_cast
    rfl
  rw [he]
  exact analyticOnNhd_const.mul (hdiff.analyticOnNhd isOpen_ball)

/-- The actual pair forcing is holomorphic on the entire disk, including z = 0. -/
theorem nativeBorelPairForcing_analytic {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) :
    AnalyticOnNhd ℂ (nativeBorelPairForcing ρ) (ball (0 : ℂ) (1 / 4)) := by
  have hlocal : AnalyticOnNhd ℂ (fun z => nativeBorelLocalForcing (1 - z))
      (ball (0 : ℂ) (1 / 4)) := by
    intro z hz
    have hz' : 1 - z ∈ ball (1 : ℂ) (1 / 4) := by
      simpa only [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, sub_zero] using hz
    exact (nativeBorelLocalForcing_analytic _ hz').comp (analyticAt_const.sub analyticAt_id)
  exact hlocal.sub (nativeBorelPairAnchor_analytic hρ hρhalf)

end WP.Analysis.PainleveBorel
