import Papers.WP.Proof.Volumes.FixedGenusPuiseux
import Papers.WP.Proof.Volumes.PointMassOuter

noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis

lemma criticalRootParameter_hasDerivAt (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasDerivAt criticalRootParameter (-1/(2*(xCritical:ℂ)*criticalRootParameter z)) z := by
  have ha := criticalRootParameter_analytic z hz
  have hpow := ha.differentiableAt.hasDerivAt.pow 2
  have heq : (fun w : ℂ => (criticalRootParameter w)^2) =
      (fun w : ℂ => 1-w/(xCritical:ℂ)) := funext criticalRootParameter_sq
  change HasDerivAt (fun w => (criticalRootParameter w)^2) _ z at hpow
  rw [heq] at hpow
  have hlin : HasDerivAt (fun w : ℂ => 1-w/(xCritical:ℂ)) (-1/(xCritical:ℂ)) z := by
    convert! (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).div_const (xCritical:ℂ)) using 1; simp [neg_div,one_div]
  have he := hpow.unique hlin
  have hx : (xCritical:ℂ) ≠ 0 := by exact_mod_cast critical_x_pos.ne'
  have hs := criticalRootParameter_ne_zero z hz
  convert ha.differentiableAt.hasDerivAt using 1
  simp only [Nat.cast_ofNat,show 2-1=1 by omega,pow_one] at he
  field_simp [hx,hs] at he ⊢
  linear_combination -he

def planarRemainder (d : CriticalFoldData) (P : PsiTheory) (z : ℂ) : ℂ :=
  universalV P z-(d.c:ℂ)⁻¹/criticalRootParameter z

lemma planarRemainder_analytic (d : CriticalFoldData) (P : PsiTheory)
    (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (planarRemainder d P) z := by
  apply AnalyticAt.sub
  · change AnalyticAt ℂ (iteratedDeriv 3 (Phi P 0)) z
    simpa only [iteratedDeriv_eq_iterate] using
      (Phi_analyticAt_open_disk P 0 z hz).iterated_deriv 3
  · exact analyticAt_const.div (criticalRootParameter_analytic z hz)
      (criticalRootParameter_ne_zero z hz)

lemma planarRemainder_local_derivative_bound (d : CriticalFoldData) (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ z : ℂ,
      ‖z‖ < xCritical → ‖z-(xCritical:ℂ)‖ < η →
        ‖deriv (planarRemainder d P) z‖ ≤ C/‖criticalRootParameter z‖ := by
  obtain ⟨B,hB,_,hfactor⟩ := complex_analytic_linear_factor
    (fun t => d.Ξ t-1) (d.Xi_analytic.sub analyticAt_const) (by rw [d.Xi_zero,sub_self])
  let M : ℝ := ‖deriv B 0‖+1
  have hM : 0 < M := by dsimp [M];positivity
  have hb : ∀ᶠ t : ℂ in 𝓝 0, ‖deriv B t‖ < M :=
    hB.deriv.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by dsimp [M];linarith))
  have hall : ∀ᶠ t : ℂ in 𝓝 0, d.Ξ t-1=t*B t ∧ AnalyticAt ℂ B t ∧ ‖deriv B t‖ < M := by
    filter_upwards [hfactor,hB.eventually_analyticAt,hb] with t hf ha hh
    exact ⟨hf,ha,hh⟩
  obtain ⟨r,hr,hall⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨η₀,hη₀,hU⟩ := d.universalV_complex_puiseux P
  let η : ℝ := min η₀ (xCritical*r^2)
  have hη : 0 < η := lt_min hη₀ (mul_pos critical_x_pos (sq_pos_of_pos hr))
  let Ω : Set ℂ := Metric.ball 0 xCritical ∩ Metric.ball (xCritical:ℂ) η
  have hvalue (z : ℂ) (hz : z ∈ Ω) :
      planarRemainder d P z=(d.c:ℂ)⁻¹*B (criticalRootParameter z) := by
    have hn : ‖z‖ < xCritical := by simpa using hz.1
    have hnear : ‖z-(xCritical:ℂ)‖ < η := by simpa only [Metric.mem_ball,dist_eq_norm] using hz.2
    have hsmall := criticalRootParameter_small z r hr (hnear.trans_le (min_le_right _ _))
    have hf := (hall (by simpa only [dist_zero_right] using hsmall)).1
    rw [planarRemainder,hU z hn (hnear.trans_le (min_le_left _ _))]
    have hs := criticalRootParameter_ne_zero z hn
    field_simp [hs]
    linear_combination (d.c:ℂ)⁻¹*hf
  refine ⟨η,(d.c⁻¹*M)/(2*xCritical),hη,div_pos (mul_pos (inv_pos.mpr d.c_pos) hM)
    (mul_pos (by norm_num) critical_x_pos),?_⟩
  intro z hz hnear
  have hmem : z ∈ Ω := ⟨by simpa using hz,by simpa [Metric.mem_ball,dist_eq_norm] using hnear⟩
  have heq : planarRemainder d P =ᶠ[𝓝 z]
      (fun w => (d.c:ℂ)⁻¹*B (criticalRootParameter w)) := by
    filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hmem] with w hw
    exact hvalue w hw
  have hsmall := criticalRootParameter_small z r hr (hnear.trans_le (min_le_right _ _))
  have hdata := hall (by simpa only [dist_zero_right] using hsmall)
  have hder := ((hdata.2.1.differentiableAt.hasDerivAt).comp z
    (criticalRootParameter_hasDerivAt z hz)).const_mul ((d.c:ℂ)⁻¹)
  have he : deriv (planarRemainder d P) z =
      (d.c:ℂ)⁻¹*(deriv B (criticalRootParameter z)*(-1/(2*(xCritical:ℂ)*criticalRootParameter z))) :=
    heq.deriv_eq.trans hder.deriv
  rw [he,norm_mul,norm_inv,Complex.norm_of_nonneg d.c_pos.le,norm_mul,norm_div,
    norm_neg,norm_one,norm_mul,norm_mul,Complex.norm_of_nonneg critical_x_pos.le]
  norm_num only [Complex.norm_ofNat]
  have hp : 0 < ‖criticalRootParameter z‖ := norm_pos_iff.mpr (criticalRootParameter_ne_zero z hz)
  have hxp := critical_x_pos
  calc
    _ ≤ d.c⁻¹*(M*(1/(2*xCritical*‖criticalRootParameter z‖))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdata.2.2.le (by positivity)) (inv_nonneg.mpr d.c_pos.le)
    _ = _ := by ring

lemma universalV_inverse_identity (P : PsiTheory) (z : ℂ) (hz : ‖z‖ < xCritical) :
    universalV P z=(deriv X (PositiveConvolution.planarInverse P z))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [mul_comm,universalV] using PositiveConvolution.planar_inverse_derivative_identity P z hz

lemma universalV_derivative_identity (P : PsiTheory) (z : ℂ) (hz : ‖z‖ < xCritical) :
    deriv (universalV P) z =
      -iteratedDeriv 2 X (PositiveConvolution.planarInverse P z) /
        (deriv X (PositiveConvolution.planarInverse P z))^3 := by
  have hy : HasDerivAt (PositiveConvolution.planarInverse P) (universalV P z) z := by
    have h := (PositiveConvolution.planarInverse_analyticAt P z hz).differentiableAt.hasDerivAt
    rwa [PositiveConvolution.deriv_planarInverse_eq] at h
  have hX : HasDerivAt (deriv X) (iteratedDeriv 2 X (PositiveConvolution.planarInverse P z))
      (PositiveConvolution.planarInverse P z) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using
      ((X_differentiable.analyticAt (PositiveConvolution.planarInverse P z)).deriv).differentiableAt.hasDerivAt
  have hn := PositiveConvolution.derivX_planarInverse_ne_zero P z hz
  have hi := (hX.comp z hy).inv hn
  change HasDerivAt (fun w => (deriv X (PositiveConvolution.planarInverse P w))⁻¹)
    (-(iteratedDeriv 2 X (PositiveConvolution.planarInverse P z)*universalV P z) /
      (deriv X (PositiveConvolution.planarInverse P z))^2) z at hi
  have heq : universalV P =ᶠ[𝓝 z]
      (fun w => (deriv X (PositiveConvolution.planarInverse P w))⁻¹) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball 0 xCritical by simpa using hz)] with w hw
    exact universalV_inverse_identity P w (by simpa using hw)
  rw [heq.deriv_eq,hi.deriv,universalV_inverse_identity P z hz]
  field_simp

lemma planarRemainder_derivative_identity (d : CriticalFoldData) (P : PsiTheory)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    deriv (planarRemainder d P) z =
      -iteratedDeriv 2 X (PositiveConvolution.planarInverse P z) /
        (deriv X (PositiveConvolution.planarInverse P z))^3 -
      (d.c:ℂ)⁻¹/(2*(xCritical:ℂ)*(criticalRootParameter z)^3) := by
  have hU : DifferentiableAt ℂ (universalV P) z := by
    change DifferentiableAt ℂ (iteratedDeriv 3 (Phi P 0)) z
    exact (by simpa only [iteratedDeriv_eq_iterate] using
      (Phi_analyticAt_open_disk P 0 z hz).iterated_deriv 3 : AnalyticAt ℂ (iteratedDeriv 3 (Phi P 0)) z).differentiableAt
  have hs := criticalRootParameter_ne_zero z hz
  have hD := (criticalRootParameter_hasDerivAt z hz).inv hs
  have hlead := hD.const_mul ((d.c:ℂ)⁻¹)
  have hd := hU.hasDerivAt.sub hlead
  have he : (fun w => universalV P w-(d.c:ℂ)⁻¹*(criticalRootParameter w)⁻¹) =
      planarRemainder d P := by funext w; simp only [planarRemainder,div_eq_mul_inv]
  change HasDerivAt (fun w => universalV P w-(d.c:ℂ)⁻¹*(criticalRootParameter w)⁻¹) _ z at hd
  rw [he] at hd
  rw [hd.deriv,universalV_derivative_identity P z hz]
  field_simp

lemma criticalRootParameter_continuousOn_closed :
    ContinuousOn criticalRootParameter (Metric.closedBall (0:ℂ) xCritical) := by
  intro z hz
  have hn : ‖z‖ ≤ xCritical := by simpa using hz
  have hr : z.re ≤ xCritical := (Complex.re_le_norm z).trans hn
  have hgap : 0 ≤ (1-z/(xCritical:ℂ)).re := by
    rw [Complex.sub_re,Complex.one_re,Complex.div_ofReal_re]
    have h := (div_le_one critical_x_pos).mpr hr
    linarith
  exact ((Complex.continuousAt_sqrt (Or.inl hgap)).comp
    (f := fun w : ℂ => 1-w/(xCritical:ℂ))
    (by fun_prop : ContinuousAt (fun w : ℂ => 1-w/(xCritical:ℂ)) z)).continuousWithinAt

lemma criticalRootParameter_ne_zero_of_ne (z : ℂ) (hz : z ≠ (xCritical:ℂ)) :
    criticalRootParameter z ≠ 0 := by
  intro h
  have he := criticalRootParameter_sq z
  rw [h,zero_pow (by norm_num)] at he
  have hd : z/(xCritical:ℂ)=1 := by linear_combination he
  apply hz
  have hx : (xCritical:ℂ) ≠ 0 := by exact_mod_cast critical_x_pos.ne'
  simpa only [one_mul] using (div_eq_iff hx).mp hd

lemma planarRemainder_outer_derivative_bound (d : CriticalFoldData) (P : PsiTheory)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z-(xCritical:ℂ)‖ →
      ‖deriv (planarRemainder d P) z‖ ≤ C := by
  let S : Set ℂ := Metric.closedBall 0 xCritical ∩ {z | η ≤ ‖z-(xCritical:ℂ)‖}
  have hS : IsCompact S := (isCompact_closedBall (0:ℂ) xCritical).inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
  have hne (z : ℂ) (hz : z ∈ S) : z ≠ (xCritical:ℂ) := by
    intro he
    have hh := hz.2
    change η ≤ ‖z-(xCritical:ℂ)‖ at hh
    rw [he,sub_self,norm_zero] at hh
    linarith
  have hn (z : ℂ) (hz : z ∈ S) : ‖z‖ ≤ xCritical := by simpa using hz.1
  have hY : ContinuousOn (PositiveConvolution.closedPlanarInverse P) S :=
    (PositiveConvolution.closedPlanarInverse_continuousOn P).mono inter_subset_left
  have hXa : ContinuousOn (fun z => deriv X (PositiveConvolution.closedPlanarInverse P z)) S :=
    X_differentiable.deriv.continuous.comp_continuousOn hY
  have hXb : ContinuousOn (fun z => iteratedDeriv 2 X (PositiveConvolution.closedPlanarInverse P z)) S :=
    (iteratedDeriv_X_differentiable 2).continuous.comp_continuousOn hY
  have hXne (z : ℂ) (hz : z ∈ S) : deriv X (PositiveConvolution.closedPlanarInverse P z) ≠ 0 :=
    derivX_ne_zero_of_norm_lt _
      (PositiveConvolution.closedPlanarInverse_norm_lt P z (hn z hz) (hne z hz))
  have hs : ContinuousOn criticalRootParameter S :=
    criticalRootParameter_continuousOn_closed.mono inter_subset_left
  have hsc (z : ℂ) (hz : z ∈ S) : criticalRootParameter z ≠ 0 :=
    criticalRootParameter_ne_zero_of_ne z (hne z hz)
  let F : ℂ → ℂ := fun z =>
    -iteratedDeriv 2 X (PositiveConvolution.closedPlanarInverse P z) /
      (deriv X (PositiveConvolution.closedPlanarInverse P z))^3 -
    (d.c:ℂ)⁻¹/(2*(xCritical:ℂ)*(criticalRootParameter z)^3)
  have hF : ContinuousOn F S := by
    apply ContinuousOn.sub
    · exact hXb.neg.div (hXa.pow 3) (fun z hz => pow_ne_zero _ (hXne z hz))
    · apply ContinuousOn.div continuousOn_const
      · exact continuousOn_const.mul (hs.pow 3)
      · intro z hz
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast critical_x_pos.ne'))
          (pow_ne_zero _ (hsc z hz))
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hF
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz hnear
  have hm : z ∈ S := ⟨by simpa using hz.le,hnear⟩
  have he : deriv (planarRemainder d P) z=F z := by
    rw [planarRemainder_derivative_identity d P z hz]
    dsimp [F]
    rw [PositiveConvolution.closedPlanarInverse_eq_inside P z hz]
  rw [he]
  exact (hC z hm).trans (le_max_right _ _)

lemma planarRemainder_global_derivative_bound (d : CriticalFoldData) (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < xCritical →
      ‖deriv (planarRemainder d P) z‖ ≤ C*(1+1/‖criticalRootParameter z‖) := by
  obtain ⟨η,C₀,hη,hC₀,hlocal⟩ := planarRemainder_local_derivative_bound d P
  obtain ⟨C₁,hC₁,houter⟩ := planarRemainder_outer_derivative_bound d P η hη
  let C : ℝ := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro z hz
  have hroot : 0 ≤ 1/‖criticalRootParameter z‖ := by positivity
  by_cases hn : ‖z-(xCritical:ℂ)‖ < η
  · have h := hlocal z hz hn
    have hb := mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hroot
    dsimp [C] at *
    simp only [div_eq_mul_inv,one_mul] at h hroot hb ⊢
    nlinarith
  · have h := houter z hz (le_of_not_gt hn)
    have hb : C₁ ≤ C := le_max_right _ _
    nlinarith

end WP.Analysis
