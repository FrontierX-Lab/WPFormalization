import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualInvariantScalar

/-! A literal continuous formula for the product of the two original densities.
It cancels the removable endpoint quotient only after proving the equality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

noncomputable def actualInvariantJoint (θ b:ℝ):ℝ:=
  (2*H b/Real.cos WP.firstJ₀Zero)*(deriv H (Real.pi-θ)*
    (actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ-b))))

lemma actualInvariantJoint_continuous : Continuous (fun p:ℝ×ℝ=>actualInvariantJoint p.1 p.2) := by
  have hH:=actual_H_continuous
  have hd:=actual_H_deriv_continuous
  have hA:=actualFPrimitive_continuous
  unfold actualInvariantJoint
  fun_prop

lemma actualInvariantJoint_eq_density (θ b:ℝ) (hθ:θ∈Ico 0 Real.pi)
    (hb:b∈Icc 0 Real.pi) :
    stationaryTypeDensity θ*spineTransitionDensity θ b=actualInvariantJoint θ b := by
  rw [actual_transition_density_formula θ b ⟨hθ.1,hθ.2.le⟩ hb]
  unfold stationaryTypeDensity actualInvariantJoint
  field_simp [ne_of_gt (criticalH_native_pos θ hθ),ne_of_lt actual_cos_first_zero_neg]

lemma actualInvariantJoint_pi_zero (b:ℝ) : actualInvariantJoint Real.pi b=0 := by
  unfold actualInvariantJoint
  rw [sub_self,(actual_H_hasDerivAt 0).deriv]
  ring

lemma actualInvariantJoint_nonneg (θ b:ℝ) (hθ:θ∈Icc 0 Real.pi)
    (hb:b∈Icc 0 Real.pi) : 0 ≤ actualInvariantJoint θ b := by
  rcases lt_or_eq_of_le hθ.2 with hlt|heq
  · rw [←actualInvariantJoint_eq_density θ b ⟨hθ.1,hlt⟩ hb]
    exact mul_nonneg (actual_stationary_density_nonneg θ hθ)
      (actual_transition_density_nonneg θ b ⟨hθ.1,hlt⟩ hb)
  · rw [heq,actualInvariantJoint_pi_zero]

lemma actualInvariantJoint_integral (b:ℝ) (hb:b∈Icc 0 Real.pi) :
    (∫θ:ℝ in 0..Real.pi,actualInvariantJoint θ b)=stationaryTypeDensity b := by
  unfold actualInvariantJoint
  rw [intervalIntegral.integral_const_mul,actual_invariant_inner_integral b hb]
  unfold stationaryTypeDensity
  rw [(actual_H_hasDerivAt (Real.pi-b)).deriv]
  ring

lemma actualInvariantJoint_lintegral (b:ℝ) (hb:b∈Icc 0 Real.pi) :
    (∫⁻θ in Ico 0 Real.pi,ENNReal.ofReal (actualInvariantJoint θ b))=
      ENNReal.ofReal (stationaryTypeDensity b) := by
  have hc:Continuous (fun θ:ℝ=>actualInvariantJoint θ b):=by
    have hd:=actual_H_deriv_continuous
    have hA:=actualFPrimitive_continuous
    unfold actualInvariantJoint
    fun_prop
  have hi:Integrable (fun θ:ℝ=>actualInvariantJoint θ b) (volume.restrict (Ico 0 Real.pi)):=
    hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hn:0≤ᵐ[volume.restrict (Ico 0 Real.pi)] (fun θ:ℝ=>actualInvariantJoint θ b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    exact actualInvariantJoint_nonneg θ b ⟨hθ.1,hθ.2.le⟩ hb
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,integral_Ico_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le Real.pi_pos.le,actualInvariantJoint_integral b hb]

end WP.V5.Brownian.StationaryAnalytic
