import Papers.WP.Proof.Analysis.V5SourcePhaseCoordinates

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

theorem phase_construction_integral_eta_proved (S : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hS0 : S 0 = 0) (_hsreal : (deriv S 0).im = 0) (hspos : 0 < (deriv S 0).re) :
    ∃ R : ℝ, 0 < R ∧ ∃ x Q : ℂ → ℂ, ∃ η Z : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ x (Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ Q (Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ η (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ Z (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
      AnalyticOnNhd ℂ (sourceSecondIntegral S x) (Metric.ball 0 R ×ˢ Metric.ball 0 R) ∧
      x 0 = 0 ∧ deriv x 0 = (deriv S 0)⁻¹ ∧ Q 0 = deriv S 0 ∧
      η 0 = iteratedDeriv 2 S 0/2 ∧
      (∀ ν : ℂ, ‖ν‖ < R →
        x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν) ∧ Q ν ≠ 0 ∧
        (ν ≠ 0 → Q ν = ν/x ν) ∧
        sourcePhaseResidual S x Q (x ν) ν = 0 ∧
        deriv (fun z => sourcePhaseResidual S x Q z ν) (x ν) = 0 ∧
        sourceForwardPhase x Q η (x ν,ν) = ν) ∧
      (∀ z ν : ℂ, ‖z‖ < R → ‖ν‖ < R →
        sourcePhaseResidual S x Q z ν =
          (z-x ν)^2*sourceSecondIntegral S x (z,ν) ∧
        Summable (sourceEtaTail x Q (z,ν) (η (z,ν))) ∧
        sourceEtaEquation S x Q (z,ν) (η (z,ν)) = 0) ∧
      AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => sourceEtaEquation S x Q v.1 v.2)
        ((0,0),iteratedDeriv 2 S 0/2) ∧
      sourceEtaEquation S x Q (0,0) (iteratedDeriv 2 S 0/2) = 0 ∧
      deriv (fun e : ℂ => sourceEtaEquation S x Q (0,0) e) (iteratedDeriv 2 S 0/2) = -1 ∧
      deriv (fun z : ℂ => sourceForwardPhase x Q η (z,0)) 0 = deriv S 0 ∧
      (∀ z : ℂ, ‖z‖ < R → sourceForwardPhase x Q η (z,0) = S z) ∧
      (∀ ν : ℂ, ‖ν‖ < R → Z (0,ν) = 0 ∧ Z (ν,ν) = x ν) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R →
        sourceForwardPhase x Q η (Z (u,ν),ν) = u ∧
        phaseQuotient Z u ν ≠ 0 ∧
        S (Z (u,ν))-u-ν*Complex.log (phaseQuotient Z u ν) = sourcePhaseConstant S x Q ν) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0,
        Z (sourceForwardPhase x Q η v,v.2) = v.1) := by
  obtain ⟨x,Q,η,Z,hx,hQ,hη,hZ,hD,hx0,hxd,hQ0,hη0,hSaddle,hData,hEA,hE0,hEd,hFd,hZero,hAxes,hInv,hBack⟩ :=
    exists_source_phase_coordinates_germ S hS hS0 hspos
  have hν := hx.eventually_analyticAt.and
    (hQ.eventually_analyticAt.and (hSaddle.and hAxes))
  have hv := hη.eventually_analyticAt.and
    (hZ.eventually_analyticAt.and (hD.eventually_analyticAt.and (hData.and hInv)))
  obtain ⟨r1,hr1,hball1⟩ := Metric.eventually_nhds_iff.mp hν
  obtain ⟨r2,hr2,hball2⟩ := Metric.eventually_nhds_iff.mp hv
  obtain ⟨r3,hr3,hball3⟩ := Metric.eventually_nhds_iff.mp hZero
  let R : ℝ := min r1 (min r2 r3)
  have hR : 0 < R := lt_min hr1 (lt_min hr2 hr3)
  have hR1 : R ≤ r1 := min_le_left _ _
  have hR2 : R ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  have hN (ν : ℂ) (hn : ‖ν‖ < R) := hball1
    (by simpa only [dist_zero_right] using hn.trans_le hR1)
  have hP (z ν : ℂ) (hz : ‖z‖ < R) (hn : ‖ν‖ < R) := @hball2 (z,ν)
    (by simpa only [dist_zero_right,Prod.norm_def] using (max_lt hz hn).trans_le hR2)
  refine ⟨R,hR,x,Q,η,Z,?_,?_,?_,?_,?_,hx0,hxd,hQ0,hη0,?_,?_,hEA,hE0,hEd,hFd,?_,?_,?_,hBack⟩
  · intro ν hν
    exact (hN ν (by simpa only [Metric.mem_ball,dist_zero_right] using hν)).1
  · intro ν hν
    exact (hN ν (by simpa only [Metric.mem_ball,dist_zero_right] using hν)).2.1
  · intro v hv
    exact (hP v.1 v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.1)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).1
  · intro v hv
    exact (hP v.1 v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.1)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).2.1
  · intro v hv
    exact (hP v.1 v.2 (by simpa only [Metric.mem_ball,dist_zero_right] using hv.1)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hv.2)).2.2.1
  · intro ν hn
    exact (hN ν hn).2.2.1
  · intro z ν hz hn
    exact (hP z ν hz hn).2.2.2.1
  · intro z hz
    exact hball3 (by simpa only [dist_zero_right] using hz.trans_le hR3)
  · intro ν hn
    exact (hN ν hn).2.2.2
  · intro u ν hu hn
    exact (hP u ν hu hn).2.2.2.2

end WP.Analysis.V5
