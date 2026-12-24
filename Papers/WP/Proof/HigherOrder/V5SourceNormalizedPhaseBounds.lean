import Papers.WP.Proof.HigherOrder.V5SourceUniformTiltDomain

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma physical_mean_variance_positive (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) :
    0 < Psi x ∧ 0 < euler Psi x := by
  have hy := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hYpos : 0 < inverseY x := by
    by_contra hn
    have hz : inverseY x = 0 := le_antisymm (le_of_not_gt hn) hy.1.1
    rw [hz,XR_zero] at hy
    linarith [hy.2,hx.1]
  refine ⟨?_,mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)⟩
  rw [←hy.2]
  exact ratioSaddle_mean_pos (inverseY x) ⟨hYpos,hy.1.2⟩

/-- The proved numerical germs identify the actual global source on its
genuine standardized tilt domain. No complex-growth conclusion is assumed. -/
lemma given_source_normalized_phase_bounds (p : ℕ) (hp : 1 ≤ p) (Ω U : Set ℂ)
    (S Bc Yc : ℂ → ℂ) (cU : ℝ) (hcU : 0 < cU)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hmap : ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let M := min h (h*Psi x)
      let σ := Real.sqrt (h*euler Psi x)
      ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
        (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧ x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical) :
    ∃ c D : ℝ, 0 < c ∧ c ≤ cU ∧ 0 < D ∧
      ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        ∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt M →
          h*‖S ((x:ℂ)*Complex.exp (w/(σ:ℂ)))-S x-(Psi x:ℂ)*w/(σ:ℂ)‖ ≤ D*‖w‖^2 ∧
          ‖Bc ((x:ℂ)*Complex.exp (w/(σ:ℂ)))/Bc x‖ ≤ Real.exp (D*‖w‖) := by
  obtain ⟨_c0,cN,D,_hc0,hcN,hD,hNR⟩ := WP.V5.Task2.HigherOrder.normalized_radius p hp
  let c : ℝ := min cU cN
  have hc : 0 < c := lt_min hcU hcN
  have hccU : c ≤ cU := min_le_left _ _
  have hccN : c ≤ cN := min_le_right _ _
  obtain ⟨_hU,_hpre,_hUdisk,_hcover,hSa,hBa,_hYa,_hS0,_hSd,_hB0,_hY0,_hbranch,htrace⟩ := hsource
  refine ⟨c,D,hc,hccU,hD,?_⟩
  intro h hh x hx
  dsimp only
  let M : ℝ := min h (h*Psi x)
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  let rad : ℝ := c*Real.sqrt M
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hpos := physical_mean_variance_positive x hx
  have hM : 0 < M := lt_min hhp (mul_pos hhp hpos.1)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hhp hpos.2)
  have hrad : 0 < rad := mul_pos hc (Real.sqrt_pos.mpr hM)
  obtain ⟨φ,ψ,hφ,hψ,htr,_hrawbound,hscale⟩ := (hNR x hx).1
  let ρ : ℝ := _c0*min 1 (1-x/xCritical)
  have hscale0 : cN*Real.sqrt M ≤ σ*ρ := (hscale h hh).1
  have hnorm (w : ℂ) (hw : ‖w‖ ≤ rad) : ‖w‖ ≤ σ*ρ :=
    hw.trans ((mul_le_mul_of_nonneg_right hccN (Real.sqrt_nonneg M)).trans hscale0)
  have hdivnorm (w : ℂ) (hw : ‖w‖ ≤ rad) : ‖w/(σ:ℂ)‖ ≤ ρ := by
    rw [norm_div,Complex.norm_of_nonneg hσ.le]
    exact (div_le_iff₀ hσ).mpr ((hnorm w hw).trans_eq (mul_comm σ ρ))
  have hwindow (w : ℂ) (hw : ‖w‖ ≤ rad) := hmap h hh x hx w
    (hw.trans (mul_le_mul_of_nonneg_right hccU (Real.sqrt_nonneg M)))
  let tilt : ℂ → ℂ := fun w => (x:ℂ)*Complex.exp (w/(σ:ℂ))
  let Fφ : ℂ → ℂ := fun w => S (tilt w)-S x-(Psi x:ℂ)*w/(σ:ℂ)
  let Gφ : ℂ → ℂ := fun w => φ (w/(σ:ℂ))
  let FB : ℂ → ℂ := fun w => Bc (tilt w)/Bc x
  let GB : ℂ → ℂ := fun w => Complex.exp (ψ (w/(σ:ℂ)))
  have htilt (w : ℂ) : AnalyticAt ℂ tilt w := by dsimp only [tilt];fun_prop
  have hFa : AnalyticOnNhd ℂ Fφ (Metric.closedBall 0 rad) := by
    intro w hw
    have hn : ‖w‖ ≤ rad := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    exact (((hSa _ (hwindow w hn).1).comp (f := tilt) (htilt w)).sub analyticAt_const).sub (by fun_prop)
  have hGa : AnalyticOnNhd ℂ Gφ (Metric.closedBall 0 rad) := by
    intro w hw
    have hn : ‖w‖ ≤ rad := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    exact (hφ _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hdivnorm w hn)).comp
      (analyticAt_id.div_const)
  have hFBa : AnalyticOnNhd ℂ FB (Metric.closedBall 0 rad) := by
    intro w hw
    have hn : ‖w‖ ≤ rad := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    exact ((hBa _ (hwindow w hn).1).comp (f := tilt) (htilt w)).div_const
  have hGBa : AnalyticOnNhd ℂ GB (Metric.closedBall 0 rad) := by
    intro w hw
    have hn : ‖w‖ ≤ rad := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have ha : AnalyticAt ℂ (fun z : ℂ => ψ (z/(σ:ℂ))) w :=
      (hψ _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hdivnorm w hn)).comp
        (f := fun z : ℂ => z/(σ:ℂ)) (analyticAt_id.div_const)
    exact ha.cexp
  have hrealdata (s : ℝ) (hs : |s| ≤ rad) :
      let t := x*Real.exp (s/σ)
      t ∈ Ioo (0:ℝ) xCritical ∧ tilt (s:ℂ) = (t:ℂ) ∧ |s/σ| ≤ ρ := by
    have hn : ‖(s:ℂ)‖ ≤ rad := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hs
    refine ⟨by simpa only [Complex.ofReal_re] using (hwindow (s:ℂ) hn).2,?_,?_⟩
    · dsimp only [tilt]
      push_cast
      rfl
    · have he := hdivnorm (s:ℂ) hn
      simpa only [←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs] using he
  have hφreal : ∀ᶠ s : ℝ in 𝓝 0, Fφ s = Gφ s := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hrad] with s hs
    have hn : |s| ≤ rad := by
      exact (show |s| < rad by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hs).le
    obtain ⟨ht,htiltR,hsρ⟩ := hrealdata s hn
    let t : ℝ := x*Real.exp (s/σ)
    have hv : φ ((s:ℂ)/(σ:ℂ)) = ((extractionS t-extractionS x-Psi x*(s/σ):ℝ):ℂ) := by
      simpa only [Complex.ofReal_div,t] using (htr (s/σ) hsρ).1
    change S (tilt (s:ℂ))-S x-(Psi x:ℂ)*(s:ℂ)/(σ:ℂ) = φ ((s:ℂ)/(σ:ℂ))
    rw [hv,htiltR,(htrace t ⟨ht.1.le,ht.2⟩).1,(htrace x ⟨hx.1.le,hx.2⟩).1]
    push_cast
    ring
  have hBreal : ∀ᶠ s : ℝ in 𝓝 0, FB s = GB s := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hrad] with s hs
    have hn : |s| ≤ rad := by
      exact (show |s| < rad by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hs).le
    obtain ⟨ht,htiltR,hsρ⟩ := hrealdata s hn
    let t : ℝ := x*Real.exp (s/σ)
    have hv : ψ ((s:ℂ)/(σ:ℂ)) = ((Real.log (extractionB p t)-Real.log (extractionB p x):ℝ):ℂ) := by
      simpa only [Complex.ofReal_div,t] using (htr (s/σ) hsρ).2
    change Bc (tilt (s:ℂ))/Bc x = Complex.exp (ψ ((s:ℂ)/(σ:ℂ)))
    rw [hv,htiltR,(htrace t ⟨ht.1.le,ht.2⟩).2.1,(htrace x ⟨hx.1.le,hx.2⟩).2.1,
      ←Complex.ofReal_exp,Real.exp_sub,Real.exp_log (extractionB_pos_interior p t ⟨ht.1.le,ht.2⟩),
      Real.exp_log (extractionB_pos_interior p x ⟨hx.1.le,hx.2⟩),Complex.ofReal_div]
  have hφeq := complex_identity_of_real_germ Fφ Gφ (Metric.closedBall 0 rad) 0 hFa hGa
    (convex_closedBall (0:ℂ) rad).isPreconnected (Metric.mem_closedBall_self hrad.le) hφreal
  have hBeq := complex_identity_of_real_germ FB GB (Metric.closedBall 0 rad) 0 hFBa hGBa
    (convex_closedBall (0:ℂ) rad).isPreconnected (Metric.mem_closedBall_self hrad.le) hBreal
  intro w hw
  have hn : w ∈ Metric.closedBall 0 rad := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  have hb := (hscale h hh).2.2.2 w (hnorm w hw)
  refine ⟨?_,?_⟩
  · change h*‖Fφ w‖ ≤ _
    rw [hφeq hn]
    exact hb.1
  · change ‖FB w‖ ≤ _
    rw [hBeq hn]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hb.2)

end WP.HigherOrder.V5
