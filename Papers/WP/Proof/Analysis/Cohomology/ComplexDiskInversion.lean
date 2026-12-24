import Papers.WP.Proof.Analysis.Cohomology.ComplexInversionIntegral

noncomputable section
namespace WP.Geometry.ProjectiveDiskIntegral
open MeasureTheory Set Metric

theorem complex_closedBall_ae_ball (c : ℂ) (R : ℝ) :
    closedBall c R =ᵐ[volume] ball c R := by
  have h : ∀ᵐ z ∂(volume : Measure ℂ),z∉sphere c R := by
    rw [ae_iff]
    simpa [Metric.sphere,dist_eq_norm] using Measure.addHaar_sphere (volume : Measure ℂ) c R
  filter_upwards [h] with z hz
  have hn : dist z c≠R := hz
  apply propext
  change dist z c≤R ↔ dist z c<R
  exact ⟨fun h=>lt_of_le_of_ne h hn,le_of_lt⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem complex_integral_closedBall_eq_ball (f : ℂ → F) (c : ℂ) (R : ℝ) :
    (∫ z in closedBall c R,f z) = ∫ z in ball c R,f z :=
  setIntegral_congr_set (complex_closedBall_ae_ball c R)

theorem inverse_mem_ball_iff (R : ℝ) (hR : 0<R) (z : ℂ) (hz : z≠0) :
    z⁻¹∈ball (0:ℂ) R⁻¹ ↔ z∈(closedBall (0:ℂ) R)ᶜ := by
  simp only [mem_ball,dist_zero_right,norm_inv,mem_compl_iff,mem_closedBall,not_le]
  exact inv_lt_inv₀ (norm_pos_iff.mpr hz) hR

/-- Actual inversion changes the exterior-chart integral into the reciprocal interior
disk integral. The real Jacobian is positive and the puncture has measure zero. -/
theorem exterior_integral_eq_inverse_disk (f g : ℂ → F)
    (hfg : ∀ (z : ℂ),z≠0 → f z=(‖z‖⁻¹^4 : ℝ) • g z⁻¹)
    (R : ℝ) (hR : 0<R) :
    (∫ z in (closedBall (0:ℂ) R)ᶜ,f z) = ∫ z in closedBall (0:ℂ) R⁻¹,g z := by
  have he : (closedBall (0:ℂ) R)ᶜ.indicator f =
      fun z : ℂ => (‖z‖⁻¹^4 : ℝ) • (ball (0:ℂ) R⁻¹).indicator g z⁻¹ := by
    funext z
    by_cases hz : z=0
    · subst z
      have h0 : (0:ℂ)∉(closedBall (0:ℂ) R)ᶜ := by
        simpa only [mem_compl_iff,mem_closedBall,dist_self,not_not] using hR.le
      rw [indicator_of_notMem h0]
      simp
    · by_cases hm : z∈(closedBall (0:ℂ) R)ᶜ
      · rw [indicator_of_mem hm,indicator_of_mem ((inverse_mem_ball_iff R hR z hz).2 hm)]
        exact hfg z hz
      · rw [indicator_of_notMem hm,
          indicator_of_notMem (mt (inverse_mem_ball_iff R hR z hz).1 hm),smul_zero]
  rw [←integral_indicator measurableSet_closedBall.compl,he,
    ComplexInversion.integral_inverse,integral_indicator measurableSet_ball,
    complex_integral_closedBall_eq_ball]

end WP.Geometry.ProjectiveDiskIntegral
