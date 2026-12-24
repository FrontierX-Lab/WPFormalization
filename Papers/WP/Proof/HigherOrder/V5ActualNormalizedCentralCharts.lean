import Papers.WP.Proof.HigherOrder.V5ActualGaussianScaledJets
import Papers.WP.Proof.Analysis.V5NormalizedRadius.ActualTiltJets
import Papers.WP.Proof.Analysis.StationaryTaylorCoefficients
import Papers.WP.Proof.Analysis.CoefficientSubstitution
set_option maxHeartbeats 2500000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.V5.Stage1.NormalizedRadius
open scoped Topology

lemma second_euler_extractionS (x:ℝ) (hx:x∈Ioo (0:ℝ) xCritical) :
    ((euler^[2]) extractionS) x=euler Psi x := by
  have he:(euler extractionS)=ᶠ[𝓝 x] Psi := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact extractionS_euler_eq_Psi t ht
  change x*deriv (euler extractionS) x=x*deriv Psi x
  rw [he.deriv_eq]

lemma actual_normalized_central_charts (p:ℕ) (hp:1 ≤ p) :
    ∃ c C D:ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∀ x∈Ioo (0:ℝ) xCritical, ∀ h:ℝ, 1 ≤ h →
      let M:=min h (h*Psi x)
      let R:=c*Real.sqrt M
      let sigma:=Real.sqrt (h*euler Psi x)
      ∃ L B:ℂ→ℂ,
        AnalyticOnNhd ℂ L (Metric.ball 0 R) ∧ AnalyticOnNhd ℂ B (Metric.ball 0 R) ∧
        L 0=0 ∧ WP.coeff L 1=0 ∧ WP.coeff L 2=(1/2:ℂ) ∧ B 0=0 ∧
        (∀ w:ℂ, ‖w‖ < R → ‖L w‖ ≤ C*‖w‖^2 ∧ ‖B w‖ ≤ D) ∧
        (∀ n:ℕ, 2 ≤ n → WP.coeff L n=
          ((h*((euler^[n]) extractionS) x/((n.factorial:ℝ)*sigma^n):ℝ):ℂ)) ∧
        (∀ n:ℕ, 1 ≤ n → WP.coeff B n=
          ((((euler^[n]) (fun t=>Real.log (extractionB p t))) x/((n.factorial:ℝ)*sigma^n):ℝ):ℂ)) ∧
        (∀ u:ℝ, |u| < R →
          L (u:ℂ)=((h*(extractionS (x*Real.exp (u/sigma))-extractionS x-Psi x*(u/sigma)):ℝ):ℂ) ∧
          B (u:ℂ)=((Real.log (extractionB p (x*Real.exp (u/sigma)))-Real.log (extractionB p x):ℝ):ℂ)) := by
  obtain ⟨c0,c,C,hc0,hc,hC,hdata⟩ := normalized_radius_proved p hp
  refine ⟨c,C,C*xCritical,hc,hC,mul_pos hC xCritical_pos_parameter,?_⟩
  intro x hx h hh
  dsimp only
  let rho:ℝ := c0*min 1 (1-x/xCritical)
  let sigma:ℝ := Real.sqrt (h*euler Psi x)
  let R:ℝ := c*Real.sqrt (min h (h*Psi x))
  have hrho:0 < rho := mul_pos hc0 (lt_min zero_lt_one (critical_gap_pos x hx.2))
  have hv:0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
  have hhpos:0 < h := lt_of_lt_of_le zero_lt_one hh
  have hsigma:0 < sigma := Real.sqrt_pos.mpr (mul_pos hhpos hv)
  obtain ⟨⟨φ,ψ,hφ,hψ,htrace,hbound,hgeometry⟩,-,-,-⟩ := hdata x hx
  obtain ⟨hrad,-,-,hpoints⟩ := hgeometry h hh
  change R ≤ sigma*rho at hrad
  let L:ℂ→ℂ := fun w=>(h:ℂ)*φ (w*(sigma:ℂ)⁻¹)
  let B:ℂ→ℂ := fun w=>ψ (w*(sigma:ℂ)⁻¹)
  have hwpoint (w:ℂ) (hw:‖w‖ < R) : ‖w*(sigma:ℂ)⁻¹‖ ≤ rho := by
    rw [norm_mul,norm_inv,Complex.norm_of_nonneg hsigma.le,←div_eq_mul_inv]
    exact (div_le_iff₀ hsigma).mpr (by nlinarith [hw.le,hrad])
  have hLa:AnalyticOnNhd ℂ L (Metric.ball 0 R) := by
    intro w hw
    have hn:‖w‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    exact analyticAt_const.mul ((hφ _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hwpoint w hn)).comp
      (by fun_prop:AnalyticAt ℂ (fun w:ℂ=>w*(sigma:ℂ)⁻¹) w))
  have hBa:AnalyticOnNhd ℂ B (Metric.ball 0 R) := by
    intro w hw
    have hn:‖w‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    exact (hψ _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hwpoint w hn)).comp
      (by fun_prop:AnalyticAt ℂ (fun w:ℂ=>w*(sigma:ℂ)⁻¹) w)
  have hj := actual_phase_amplitude_jets p x rho hx hrho φ ψ
    (hφ 0 (Metric.mem_closedBall_self hrho.le)) (hψ 0 (Metric.mem_closedBall_self hrho.le)) htrace
  have hLcoeff (n:ℕ) (hn:2 ≤ n) : WP.coeff L n=
      ((h*((euler^[n]) extractionS) x/((n.factorial:ℝ)*sigma^n):ℝ):ℂ) := by
    rw [show L=(fun w=>(h:ℂ)*φ (w*(sigma:ℂ)⁻¹)) from rfl,coeff_const_mul,
      coeff_complex_scale_right,hj.2.2.2.1 n hn]
    push_cast
    rw [inv_pow]
    ring
  have hBcoeff (n:ℕ) (hn:1 ≤ n) : WP.coeff B n=
      ((((euler^[n]) (fun t=>Real.log (extractionB p t))) x/((n.factorial:ℝ)*sigma^n):ℝ):ℂ) := by
    rw [show B=(fun w=>ψ (w*(sigma:ℂ)⁻¹)) from rfl,coeff_complex_scale_right,hj.2.2.2.2 n hn]
    push_cast
    rw [inv_pow]
    ring
  refine ⟨L,B,hLa,hBa,?_,?_,?_,?_,?_,hLcoeff,hBcoeff,?_⟩
  · have he:φ 0=0 := by simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hj.1
    simp only [L,zero_mul,he,mul_zero]
  · rw [show L=(fun w=>(h:ℂ)*φ (w*(sigma:ℂ)⁻¹)) from rfl,coeff_const_mul,coeff_complex_scale_right,hj.2.1,mul_zero,mul_zero]
  · rw [hLcoeff 2 (by omega),second_euler_extractionS x hx]
    have hs:sigma^2=h*euler Psi x := Real.sq_sqrt (mul_pos hhpos hv).le
    rw [hs]
    norm_num only [Nat.factorial_two,Nat.cast_ofNat]
    have he:h*euler Psi x/(2*(h*euler Psi x))=(1/2:ℝ) := by field_simp
    rw [he]
    norm_num
  · have he:ψ 0=0 := by simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hj.2.2.1
    simp only [B,zero_mul,he]
  · intro w hw
    have hgeom := hpoints w (hw.le.trans hrad)
    have hwcast:w*(sigma:ℂ)⁻¹=w/(sigma:ℂ) := by ring
    have hLnorm:‖L w‖=h*‖φ (w/(sigma:ℂ))‖ := by
      dsimp only [L]
      rw [norm_mul,Complex.norm_of_nonneg hhpos.le,hwcast]
    refine ⟨by rw [hLnorm];exact hgeom.1,?_⟩
    exact (le_add_of_nonneg_left (norm_nonneg (φ (w*(sigma:ℂ)⁻¹)))) |>.trans
      ((hbound _ (hwpoint w hw)).trans (mul_le_mul_of_nonneg_left hx.2.le hC.le))
  · intro u hu
    have hquot:|u/sigma| ≤ rho := by
      rw [abs_div,abs_of_pos hsigma]
      exact (div_le_iff₀ hsigma).mpr (by nlinarith [hu.le,hrad])
    have ht := htrace (u/sigma) hquot
    have huc:(u:ℂ)*(sigma:ℂ)⁻¹=((u/sigma:ℝ):ℂ) := by push_cast;ring
    dsimp only [L,B]
    rw [huc,ht.1,ht.2,←Complex.ofReal_mul]
    exact ⟨rfl,rfl⟩
end WP.HigherOrder.V5
