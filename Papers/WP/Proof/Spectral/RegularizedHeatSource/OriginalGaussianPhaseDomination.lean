import Papers.WP.Proof.Spectral.RegularizedHeatSource.FourierWindowDomination
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PhaseWindowHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity

/-! The literal critical Gaussian and compact frequencies have compatible
absolute integrable majorants for a phase of cubic window mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

theorem original_gaussian_phase_domination (S P : ℝ→ℝ)
    (hS : Continuous S) (hS₀ : ∀ r,0≤S r) (hP : Continuous P)
    (A B : ℝ) (hA : 0≤A) (hAB : ∀ r,|P r|≤A) (hB : 0≤B)
    (hWin : ∀ R : ℝ,0≤R → ∫ r in Icc (-R) R,S r≤B*(R+1)^3)
    (t : ℝ) (ht : 0<t) :
    let G (r : ℝ) := Real.exp (-t*((1/4:ℝ)+r^2))
    Integrable (fun r => criticalFourierWeight r*‖S r+P r‖) ∧
      Integrable (fun r => G r*(S r+P r)) := by
  intro G
  have hSW := cubic_window_fourier_weight_integrable S hS hS₀ B hB hWin
  have hQW := critical_fourier_quadratic_integrable
  have hCW : Integrable criticalFourierWeight := by
    apply hQW.mono' measurable_critical_fourier_weight.aestronglyMeasurable
    exact ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (critical_fourier_weight_nonneg r)]
      exact le_mul_of_one_le_right (critical_fourier_weight_nonneg r) (by nlinarith)
  have hPW : Integrable (fun r => criticalFourierWeight r*‖P r‖) := by
    apply (hCW.const_mul A).mono' (measurable_critical_fourier_weight.mul hP.measurable.norm).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      change ‖criticalFourierWeight r*‖P r‖‖≤A*criticalFourierWeight r
      rw [norm_mul,Real.norm_of_nonneg (critical_fourier_weight_nonneg r),
        Real.norm_of_nonneg (norm_nonneg _),mul_comm A,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hAB r) (critical_fourier_weight_nonneg r)
  let V (r : ℝ) := S r+P r
  have hVW : Integrable (fun r => criticalFourierWeight r*‖V r‖) := by
    apply (hSW.add hPW).mono' (measurable_critical_fourier_weight.mul (hS.add hP).measurable.norm).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      change ‖criticalFourierWeight r*‖V r‖‖≤criticalFourierWeight r*S r+criticalFourierWeight r*‖P r‖
      rw [Real.norm_of_nonneg (mul_nonneg (critical_fourier_weight_nonneg r) (norm_nonneg _)),←mul_add]
      have h := norm_add_le (S r) (P r)
      rw [Real.norm_of_nonneg (hS₀ r)] at h
      exact mul_le_mul_of_nonneg_left h (critical_fourier_weight_nonneg r)
  have hGI : Integrable G := by
    apply ((integrable_exp_neg_mul_sq ht).const_mul (Real.exp (-t/4))).congr
    exact ae_of_all _ fun r => by
      change Real.exp (-t/4)*Real.exp (-t*r^2)=Real.exp (-t*((1/4:ℝ)+r^2))
      rw [←Real.exp_add]
      congr 1
      ring
  have hGV : Integrable (fun r => G r*V r) := by
    have hGS : Integrable (fun r => G r*S r) := by
      apply gaussian_phase_integrable_of_window_mass S hS hS₀ (8*B) 3 _ t ht
      intro m
      let R := (m:ℝ)+1
      have hR : 1≤R := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hPow := pow_le_pow_left₀ (by positivity : 0≤R+1) (by linarith : R+1≤2*R) 3
      rw [mul_pow] at hPow
      exact (hWin R (zero_le_one.trans hR)).trans ((mul_le_mul_of_nonneg_left hPow hB).trans_eq (by ring))
    have hGP : Integrable (fun r => G r*P r) := by
      apply (hGI.const_mul A).mono' ((by unfold G; fun_prop : Continuous G).mul hP).aestronglyMeasurable
      exact ae_of_all _ fun r => by
        change ‖G r*P r‖≤A*G r
        rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,mul_comm A]
        exact mul_le_mul_of_nonneg_left (hAB r) (Real.exp_pos _).le
    exact (hGS.add hGP).congr (ae_of_all _ fun r => (mul_add _ _ _).symm)
  exact ⟨hVW,hGV⟩

end WP.V5.Stage1.RegularizedHeat
