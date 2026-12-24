import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Series
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! True absolute waist integration, retaining the physical sinh(s/2)/(4pi²)
weight. Compact logarithmic and long-waist exponential estimates are proved
upstream on the original infinite-area funnel, never postulated here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelLaplace
open MeasureTheory Set Real
open WP.V5.Spectral.FunnelWaistBorel

def waistWeight (s : ℝ) : ℝ := sinh (s/2)/(4*Real.pi^2)

theorem waistWeight_continuous : Continuous waistWeight := by
  unfold waistWeight
  fun_prop

theorem waistWeight_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ waistWeight s := by
  unfold waistWeight
  exact div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (by positivity)

theorem waistWeight_le_exp (s : ℝ) : waistWeight s ≤ exp (s/2)/(4*Real.pi^2) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (s/2),Real.exp_pos (-(s/2))]

theorem log_weight_integrable (S C : ℝ) :
    IntegrableOn (fun s => waistWeight s*C*(1+|log s|)) (Ioc 0 S) := by
  have hlog : IntervalIntegrable (fun s : ℝ => 1+|log s|) volume 0 S :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log' (a:=(0:ℝ)) (b:=S)).abs
  exact (hlog.continuousOn_mul (show ContinuousOn (fun s => waistWeight s*C) (uIcc (0:ℝ) S) by
    exact (waistWeight_continuous.mul continuous_const).continuousOn)).1

theorem exp_weight_integrable (S C t : ℝ) (hS : 0 ≤ S) (ht : 1/2 < t) (hC : 0 ≤ C) :
    IntegrableOn (fun s => waistWeight s*C*exp (-t*s)) (Ioi S) := by
  have hi := (integrableOn_exp_mul_Ioi (a:=1/2-t) (by linarith) S).const_mul (C/(4*Real.pi^2))
  apply hi.mono' ?_ ?_
  · exact ((waistWeight_continuous.mul continuous_const).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hS.trans hs.le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (mul_nonneg (waistWeight_nonneg hs0) hC) (exp_pos _).le)]
    calc
      _ ≤ (exp (s/2)/(4*Real.pi^2))*C*exp (-t*s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (waistWeight_le_exp s) hC)
          (exp_pos _).le
      _ = C/(4*Real.pi^2)*exp ((1/2-t)*s) := by
        rw [show (1/2-t)*s=s/2+(-t*s) by ring,exp_add]
        ring

/-- THE SAME original physical orbital test is absolutely integrable over
ALL positive waists, with no upper/lower waist cutoff or imaginary cutoff. -/
theorem original_weighted_orbital_integrable (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (fun s => (waistWeight s:ℂ)*complexOrbital (laplaceTest z) s) (Ioi 0) := by
  obtain ⟨t,S,C,ht,hta,hS,hC,hb⟩ := original_orbital_long_waist_bound z.re hz
  obtain ⟨D,hD,hd⟩ := original_orbital_compact_log_bound S z.re hS hz
  have hm : AEStronglyMeasurable
      (fun s => (waistWeight s:ℂ)*complexOrbital (laplaceTest z) s) volume :=
    ((Complex.continuous_ofReal.comp waistWeight_continuous).measurable.mul
      (original_laplace_orbital_measurable z)).aestronglyMeasurable
  have hnear : IntegrableOn
      (fun s => (waistWeight s:ℂ)*complexOrbital (laplaceTest z) s) (Ioc 0 S) := by
    apply (log_weight_integrable S D).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (waistWeight_nonneg hs.1.le)]
    calc
      _ ≤ waistWeight s*(D*(1+|log s|)) :=
        mul_le_mul_of_nonneg_left (hd s hs.1 hs.2 z le_rfl) (waistWeight_nonneg hs.1.le)
      _ = _ := by ring
  have hfar : IntegrableOn
      (fun s => (waistWeight s:ℂ)*complexOrbital (laplaceTest z) s) (Ioi S) := by
    apply (exp_weight_integrable S C t hS.le ht hC.le).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hS.trans hs
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (waistWeight_nonneg hs0.le)]
    calc
      _ ≤ waistWeight s*(C*exp (-t*s)) :=
        mul_le_mul_of_nonneg_left (hb s hs0 hs.le z le_rfl) (waistWeight_nonneg hs0.le)
      _ = _ := by ring
  have hu := integrableOn_union.mpr ⟨hnear,hfar⟩
  have he : Ioc (0:ℝ) S ∪ Ioi S = Ioi 0 := by
    ext s
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hS.trans h
    · intro h
      by_cases hs : s ≤ S
      · exact Or.inl ⟨h,hs⟩
      · exact Or.inr (lt_of_not_ge hs)
  exact he ▸ hu
end WP.V5.Spectral.FunnelLaplace
