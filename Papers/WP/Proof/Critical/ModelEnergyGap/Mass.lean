import Papers.WP.Proof.Critical.PantsUI.EnergyMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact physical normalization and infinite total model intensity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ModelGap
open Set Filter MeasureTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.PantsTrimming
open WP.V5.Stage1.PantsUI
open scoped _root_.Topology ENNReal NNReal

theorem physical_mass_closed (c S : ℝ) (hS : 0≤S) :
    mass c S=c^2/(4*Real.pi^2)*(Real.cosh (S/2)-1) := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => 2*Real.cosh (s/2)) (Real.sinh (x/2)) x := by
    have hx : HasDerivAt (fun s : ℝ => 2*Real.cosh (s/2))
        (2*(Real.sinh (x/2)*(1/2))) x := ((hasDerivAt_id x).div_const 2).cosh.const_mul 2
    convert hx using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_hx : x∈uIcc (0:ℝ) S) => hd x)
    ((Real.continuous_sinh.comp (continuous_id.div_const 2)).intervalIntegrable 0 S)
  change (∫s in Ioc (0:ℝ) S,c^2/(8*Real.pi^2)*Real.sinh (s/2))=_
  rw [integral_const_mul,← intervalIntegral.integral_of_le hS,hi]
  norm_num only [zero_div,Real.cosh_zero,mul_one]
  ring

theorem physical_mass_tendsto_infinity (c : ℝ) (hc : 0<c) :
    Tendsto (mass c) atTop atTop := by
  have hcosh : Tendsto (fun S : ℝ => Real.cosh (S/2)) atTop atTop := by
    apply tendsto_atTop_mono (fun S => ?_)
      ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).atTop_div_const
        (by norm_num : (0:ℝ)<2))
    rw [Real.cosh_eq]
    change Real.exp (S/2)/2 ≤ (Real.exp (S/2)+Real.exp (-(S/2)))/2
    nlinarith [Real.exp_pos (-(S/2))]
  have hcoef : 0<c^2/(4*Real.pi^2) := by positivity
  have hshift : Tendsto (fun S : ℝ => Real.cosh (S/2)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (hcosh.eventually_ge_atTop (b+1)).mono (fun S hS => by linarith)
  have h := hshift.const_mul_atTop hcoef
  exact h.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun S hS => (physical_mass_closed c S hS).symm))

theorem original_energy_prefix_at_waist (c : ℝ) (hE : ModelEnergyRange)
    (S : ℝ) (hS : 0≤S) :
    energyIntensity c hE {e : ActualOperator.LowEnergy | e.val ≤ modelEnergy S}=
      ENNReal.ofReal (mass c S) :=
  original_energy_prefix_mass c hE (modelEnergy S) S hS
    (fun _s hs => modelEnergy_strictMonoOn.le_iff_le hs hS)

theorem original_energyIntensity_total_infinite (c : ℝ) (hc : 0<c)
    (hE : ModelEnergyRange) : energyIntensity c hE univ=⊤ := by
  have hm : Tendsto (fun k : ℕ => ENNReal.ofReal (mass c k)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp
      ((physical_mass_tendsto_infinity c hc).comp tendsto_natCast_atTop_atTop)
  have hle (k : ℕ) : ENNReal.ofReal (mass c k) ≤ energyIntensity c hE univ := by
    rw [← original_energy_prefix_at_waist c hE k (by positivity)]
    exact measure_mono (subset_univ _)
  exact top_unique (le_of_tendsto' hm hle)

theorem physical_void_tendsto_zero (c : ℝ) (hc : 0<c) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (-mass c k))) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((physical_mass_tendsto_infinity c hc).comp tendsto_natCast_atTop_atTop))
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using h

end WP.V5.Stage1.ModelGap
