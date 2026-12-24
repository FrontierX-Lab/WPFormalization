import Papers.WP.Proof.Analysis.AnalyticImplicitScalar

noncomputable section
namespace WP.V5.FoundationsOrdinaryReuse
open Set Filter
open scoped Topology

/-- Package the existing proved analytic scalar IFT into the exact two-open-set API. -/
theorem analytic_implicit_complex_proved (F : ℂ × ℂ → ℂ) (y t : ℂ)
    (hF : AnalyticAt ℂ F (y,t)) (hzero : F (y,t) = 0)
    (hd : deriv (fun u => F (y,u)) t ≠ 0) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ t ∈ V ∧
      ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T U ∧ T y = t ∧ MapsTo T U V ∧
        ∀ y' ∈ U, ∀ t' ∈ V, F (y',t') = 0 ↔ t' = T y' := by
  have hc : HasDerivAt (fun u : ℂ => F (y,u)) (fderiv ℂ F (y,t) (0,1)) t := by
    have hi : HasDerivAt (fun u : ℂ => (y,u)) (0,1) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    simpa only [Function.comp_def] using hF.differentiableAt.hasFDerivAt.comp_hasDerivAt t hi
  have hInv : (fderiv ℂ F (y,t) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    apply WP.Analysis.complex_clm_isInvertible_of_apply_one_ne_zero
    change fderiv ℂ F (y,t) (0,1) ≠ 0
    rw [←hc.deriv]
    exact hd
  obtain ⟨T,hT,hTy,_hTE,huniq,_hder⟩ := WP.Analysis.exists_analytic_implicit_scalar F (y,t) hF hInv
  have hq : ∀ᶠ q : ℂ × ℂ in 𝓝 (y,t), F q = 0 ↔ T q.1 = q.2 := by
    simpa only [hzero] using huniq
  obtain ⟨ε,hε,hqball⟩ := Metric.eventually_nhds_iff.mp hq
  have hnear : ∀ᶠ u : ℂ in 𝓝 y, AnalyticAt ℂ T u ∧ dist (T u) t < ε/2 := by
    have hm : Metric.ball t (ε/2) ∈ 𝓝 (T y) := by
      rw [hTy]
      exact Metric.ball_mem_nhds t (by positivity)
    have hv : ∀ᶠ u : ℂ in 𝓝 y, T u ∈ Metric.ball t (ε/2) :=
      hT.continuousAt.eventually hm
    filter_upwards [hT.eventually_analyticAt,hv] with u hu hvu
    exact ⟨hu,hvu⟩
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp hnear
  let U : Set ℂ := Metric.ball y (min δ (ε/2))
  let V : Set ℂ := Metric.ball t (ε/2)
  have hUr : 0 < min δ (ε/2) := lt_min hδ (by positivity)
  have hulocal (u : ℂ) (hu : u ∈ U) : AnalyticAt ℂ T u ∧ dist (T u) t < ε/2 := by
    apply hlocal
    exact (Metric.mem_ball.mp hu).trans_le (min_le_left _ _)
  refine ⟨U,V,Metric.isOpen_ball,Metric.isOpen_ball,Metric.mem_ball_self hUr,
    Metric.mem_ball_self (by positivity),T,fun u hu => (hulocal u hu).1,hTy,?_,?_⟩
  · intro u hu
    exact (hulocal u hu).2
  · intro u hu v hv
    have hdu : dist u y < ε :=
      ((Metric.mem_ball.mp hu).trans_le (min_le_right _ _)).trans (by linarith)
    have hdv : dist v t < ε := (Metric.mem_ball.mp hv).trans (by linarith)
    have hdist : dist (u,v) (y,t) < ε := by simpa only [Prod.dist_eq,max_lt_iff] using And.intro hdu hdv
    exact (hqball hdist).trans eq_comm

end WP.V5.FoundationsOrdinaryReuse
