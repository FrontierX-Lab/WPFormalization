import Papers.WP.Proof.Spectral.Funnel.IntegratedAnalytic.Dominated
import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Weighted

/-! Actual integrated geometric A(z). Its norm envelope is DERIVED on
ALL positive waists from the exact logarithmic and exponential estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.IntegratedAnalytic
open MeasureTheory Set Filter Complex ModelZeta FunnelLaplace FunnelCompact FunnelWaistBorel
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

def orbitalIntegrand (z : ℂ) (s : ℝ) : ℂ :=
  (waistWeight s : ℂ) * complexOrbital (laplaceTest z) s

def geometricA (z : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), orbitalIntegrand z s

lemma orbital_integrand_measurable (z : ℂ) : Measurable (orbitalIntegrand z) :=
  (Complex.continuous_ofReal.comp waistWeight_continuous).measurable.mul
    (original_laplace_orbital_measurable z)

lemma orbital_integrand_analytic (s : ℝ) :
    AnalyticOnNhd ℂ (fun z => orbitalIntegrand z s) (rightHalfPlane 1) := by
  by_cases hs : 0 < s
  · have he : EqOn (fun z => complexOrbital (laplaceTest z) s)
        (fun z => actualDirichletSeries ⟨s, hs⟩ z) (rightHalfPlane 1) :=
      fun z hz => (actual_dirichlet_eq_original_orbital ⟨s, hs⟩ z hz).symm
    have han := (analyticOnNhd_congr (rightHalfPlane_isOpen 1) he).2
      (actual_dirichlet_series_analytic ⟨s, hs⟩)
    exact analyticOnNhd_const.mul han
  · have he : (fun z => orbitalIntegrand z s) = fun _ : ℂ => 0 := by
      funext z
      dsimp [orbitalIntegrand, complexOrbital]
      rw [dite_eq_right hs, mul_zero]
    rw [he]
    exact analyticOnNhd_const

/-- An actual global integrable majorant BEFORE all z in a closed right
half-plane. Neither integrability nor a desired error envelope is input. -/
theorem orbital_integrand_halfplane_majorant (a : ℝ) (ha : 1 < a) :
    ∃ H : ℝ → ℝ, Integrable H (volume.restrict (Ioi 0)) ∧
      ∀ s z, a ≤ z.re → ‖orbitalIntegrand z s‖ ≤ H s := by
  obtain ⟨t, S, C, ht, _hta, hS, _hC, hb⟩ := original_orbital_long_waist_bound a ha
  obtain ⟨D, _hD, hd⟩ := original_orbital_compact_log_bound S a hS ha
  let Hnear : ℝ → ℝ := fun s => waistWeight s * D * (1 + |Real.log s|)
  let Hfar : ℝ → ℝ := fun s => waistWeight s * C * Real.exp (-t * s)
  let H : ℝ → ℝ := (Ioc (0 : ℝ) S).indicator Hnear + (Ioi S).indicator Hfar
  have hnear : Integrable ((Ioc (0 : ℝ) S).indicator Hnear) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (log_weight_integrable S D)
  have hfar : Integrable ((Ioi S).indicator Hfar) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (exp_weight_integrable S C t hS.le ht (le_of_lt _hC))
  refine ⟨H, (hnear.add hfar).restrict, ?_⟩
  intro s z hz
  by_cases hs : 0 < s
  · unfold orbitalIntegrand
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (waistWeight_nonneg hs.le)]
    by_cases hss : s ≤ S
    · have he : H s = Hnear s := by
        dsimp [H]
        rw [indicator_of_mem (show s ∈ Ioc 0 S from ⟨hs, hss⟩),
          indicator_of_notMem (show s ∉ Ioi S from not_lt_of_ge hss), add_zero]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hd s hs hss z hz) (waistWeight_nonneg hs.le)).trans_eq (by dsimp [Hnear]; ring)
    · have hgt := lt_of_not_ge hss
      have he : H s = Hfar s := by
        dsimp [H]
        rw [indicator_of_notMem (show s ∉ Ioc 0 S from fun h => hss h.2),
          indicator_of_mem (show s ∈ Ioi S from hgt), zero_add]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hb s hs hgt.le z hz) (waistWeight_nonneg hs.le)).trans_eq (by dsimp [Hfar]; ring)
  · have he : H s = 0 := by
      dsimp [H]
      rw [indicator_of_notMem (show s ∉ Ioc 0 S from fun h => hs h.1),
        indicator_of_notMem (show s ∉ Ioi S from fun h => hs (hS.trans h)), zero_add]
    rw [he]
    dsimp [orbitalIntegrand, complexOrbital]
    rw [dite_eq_right hs, mul_zero, norm_zero]

/-- The original full-waist geometric integral is genuinely holomorphic
on the ENTIRE source half-plane, not merely separately continuous. -/
theorem geometric_A_analytic : AnalyticOnNhd ℂ geometricA (rightHalfPlane 1) :=
  analytic_integral_of_halfplane_majorant (volume.restrict (Ioi 0)) orbitalIntegrand
    (fun z => (orbital_integrand_measurable z).aestronglyMeasurable)
    orbital_integrand_analytic orbital_integrand_halfplane_majorant

end WP.V5.Spectral.IntegratedAnalytic
