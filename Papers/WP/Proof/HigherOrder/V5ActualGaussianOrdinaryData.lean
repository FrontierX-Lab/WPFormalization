import Papers.WP.Proof.HigherOrder.V5ActualGaussianAmplitudePhaseFamily
import Papers.WP.Proof.HigherOrder.V5JointSourceWithTiltDomain

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining2 WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Ordinary Gaussian data are actually constructed over the SAME source
germs and true ordinary tilt domain. Every geometry and trace field is
proved, with no Gaussian coefficient/remainder/G1 estimate as a premise. -/
lemma actual_gaussian_ordinary_data (p : ℕ) (ν : ℝ) (hν : 0 < ν)
    (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (cU : ℝ) (hcU : 0 < cU)
    (hmap : ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let M := min h (h*Psi x)
      let σ := Real.sqrt (h*euler Psi x)
      ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
        (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧
        x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical) :
    Nonempty (GaussianOrdinaryData p Ω U S Bc Yc ν) := by
  obtain ⟨Dθ,Q,hcoverθ,hQ,hQ0,hQphys,F,V₀,hV₀,_hconv₀,hcover₀,hV₀Ω,hV₀F,
    R₀,hR₀,q,hq,hA,hamp,hjet,hampaxis,_hampbound,hfold⟩ :=
    actual_gaussian_amplitude_phase_family p ν hν Ω hΩ hcover
  obtain ⟨ha,_hmean⟩ := gaussian_parameter_segment_mean_lower ν hν
  obtain ⟨ρ,hρ,hangleSource⟩ := actual_source_gaussian_angle_domain ν hν F U cU hcU hmap
  let R : ℝ := min R₀ ρ
  have hR : 0 < R := lt_min hR₀ hρ
  have hbR₀ : Metric.ball (0:ℂ) R ⊆ Metric.ball 0 R₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hA₁ : AnalyticOnNhd ℂ (F.phase q) (V₀ ×ˢ Metric.ball 0 R) := hA.mono (prod_mono Subset.rfl hbR₀)
  obtain ⟨V,hV,hconv,hcoverV,hVV₀,r,hr,Uinv,hangle,hA',_hQ',hW',hU',haxes,hinv⟩ :=
    gaussian_complete_morse_geometry (densityY ν) y₀ V₀ hV₀ hcover₀ R hR (F.phase q) hA₁
      (fun Y hY => (hjet Y hY).2)
  have hVF : V ⊆ F.parameterDomain := fun Y hY => hV₀F (hVV₀ hY)
  have houter (Y u : ℂ) (hY : Y ∈ V) (hu : ‖u‖ < 4*r) : u ∈ Metric.ball (0:ℂ) R₀ :=
    hbR₀ (hangle Y hY u hu)
  have hq' : AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 (4*r)) := by
    intro v hv
    exact hq v ⟨hVV₀ hv.1,houter v.1 v.2 hv.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)⟩
  have hamp' : AnalyticOnNhd ℂ (F.amplitudeRatio Q p q) (V ×ˢ Metric.ball 0 (4*r)) := by
    intro v hv
    exact hamp v ⟨hVV₀ hv.1,houter v.1 v.2 hv.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)⟩
  have hfold' (Y u : ℂ) (hY : Y ∈ V) (hu : ‖u‖ < 4*r) :=
    hfold Y (hVV₀ hY) u (houter Y u hY hu)
  have hnormA := F.normalizers_analytic
  have hcrit := F.normalizers_critical
  have hSource := hsource
  rcases hSource with ⟨_hU,_hUconn,_hUball,hUphys,hSa,hBa,hYa,_hS0,_hSd,_hB0,_hY0,hInv,hphys⟩
  refine ⟨{
    domain := V
    radius := r
    invSqrtVariance := F.inverseVariance
    scaledMean := F.mean
    invDensity := F.inverseDensity
    q := q
    phase := F.phase q
    amplitudeRatio := F.amplitudeRatio Q p q
    morseInverse := Uinv
    domain_open := hV
    domain_convex := hconv
    domain_subset := fun Y hY => hV₀Ω (hVV₀ hY)
    covers_segment := hcoverV
    radius_pos := hr
    variance_analytic := hnormA.1.mono hVF
    mean_analytic := hnormA.2.1.mono hVF
    density_analytic := hnormA.2.2.mono hVF
    variance_critical := hcrit.1
    mean_critical := hcrit.2.1
    density_critical := hcrit.2.2
    q_analytic := hq'
    phase_analytic := hA'
    ratio_analytic := hamp'
    inverse_analytic := hU'
    normalizer_analytic := hW'
    axis_normalization := ?_
    fold_equation := ?_
    interior_trace := ?_
    inverse_equations := hinv }⟩
  · intro Y hY
    have hj := hjet Y (hVV₀ hY)
    have hu := haxes Y hY
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,hampaxis Y (hVV₀ hY),
      gaussian_second_quotient_axis (F.phase q) Y hj.2.2.2,
      hu.1,hu.2.1,hu.2.2.1,hu.2.2.2⟩
  · intro Y hY u hu
    have hf := hfold' Y u hY hu
    exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,
      gaussian_second_quotient_factor V₀ R₀ (F.phase q) hA
        (fun Y hY => ⟨(hjet Y hY).2.1,(hjet Y hY).2.2.1⟩)
        Y (hVV₀ hY) u (houter Y u hY hu)⟩
  · intro Y hY
    have hYV := hcoverV Y ⟨hY.1,hY.2.le⟩
    have hYi : Y ∈ Ioo (0:ℝ) y₀ := ⟨ha.1.trans_le hY.1,hY.2⟩
    have hδF : ((y₀-Y:ℝ):ℂ) ∈ F.domain := by
      simpa only [ActualGaussianUnits.parameterDomain,mem_ofPred_eq,Complex.ofReal_sub] using hVF hYV
    have hqBall : AnalyticOnNhd ℂ (fun u : ℂ => q (Y,u)) (Metric.ball 0 (4*r)) :=
      fun u hu => (hq' (Y,u) ⟨hYV,hu⟩).curry_right
    have hphaseBall : AnalyticOnNhd ℂ (fun u : ℂ => F.phase q (Y,u)) (Metric.ball 0 (4*r)) :=
      fun u hu => (hA' (Y,u) ⟨hYV,hu⟩).curry_right
    have hampBall : AnalyticOnNhd ℂ (fun u : ℂ => F.amplitudeRatio Q p q (Y,u)) (Metric.ball 0 (4*r)) :=
      fun u hu => (hamp' (Y,u) ⟨hYV,hu⟩).curry_right
    have hzU (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) (4*r)) :
        (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y) ∈ U := by
      have hun : ‖u‖ < 4*r := by simpa only [Metric.mem_ball,dist_zero_right] using hu
      have hucap : ‖u‖ ≤ ρ := by
        have hb := hangle Y hYV u hun
        have hn : ‖u‖ < min R₀ ρ := by simpa only [Metric.mem_ball,dist_zero_right,R] using hb
        exact hn.le.trans (min_le_right _ _)
      exact hangleSource Y hY u hucap
    have hfoldBall (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) (4*r)) :=
      (hfold' Y u hYV (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2.2.1
    have hq0 := (hjet Y (hVV₀ hYV)).1
    have hYtrace := actual_fold_source_inverse_on_ball F U Yc hYa
      (fun z hz => (hInv z hz).2.1) (fun x hx => (hphys x hx).2.2) Y hYi (4*r)
      (by positivity) q hqBall hq0 hfoldBall hzU
    have hStrace := actual_source_phase_trace_on_ball F U S hSa hUphys
      (fun x hx => (hphys x hx).1) Y hYi hδF (4*r) (by positivity) q hqBall hq0 hphaseBall hfoldBall hzU
    have hBtrace := actual_source_amplitude_trace_on_ball (densityY ν) ha.1 F Dθ Q hcoverθ hQ hQ0 hQphys
      p U Bc hBa hUphys (fun x hx => (hphys x hx).2.1) Y hY (4*r) (by positivity)
      q hqBall hq0 hampBall hfoldBall hzU
    have hn := F.normalizers_physical (densityY ν) ha.1 Y hY
    refine ⟨by simpa only [Complex.ofReal_inv] using hn.1,
      by simpa only [Complex.ofReal_div] using hn.2.1,
      by simpa only [Complex.ofReal_inv] using hn.2.2,?_⟩
    intro u hu
    have hub : u ∈ Metric.ball (0:ℂ) (4*r) := by simpa only [Metric.mem_ball,dist_zero_right] using hu
    exact ⟨hzU u hub,hYtrace u hub,hStrace u hub,hBtrace u hub⟩

end WP.HigherOrder.V5
