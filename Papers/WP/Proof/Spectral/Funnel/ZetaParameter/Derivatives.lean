import Papers.WP.Proof.Spectral.Funnel.ZetaParameter.Frame
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Parameter derivatives are actual limits of measurable difference
quotients inside the genuine half-plane. No measurable-derivative field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ZetaParameter
open WP.V5.Spectral ModelZeta
open WP.V5.Task2.CriticalMoving.Next
open Set Complex MeasureTheory Filter
open scoped _root_.Topology

lemma derivative_at_parameter_measurable (f : Waist → ℂ → ℂ)
    (hf : Measurable (fun p : Waist × RightPlane => f p.1 p.2.val))
    (hd : ∀ s : Waist, ∀ z : RightPlane, DifferentiableAt ℂ (f s) z.val)
    (b : Waist → RightPlane) (hb : Measurable b) :
    Measurable (fun s : Waist => deriv (f s) (b s).val) := by
  let t : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht : Tendsto t atTop (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have htn : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, Eventually.of_forall ?_⟩
    intro n
    change t n ≠ 0
    dsimp [t]
    exact_mod_cast (one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
  have hplus (n : ℕ) (s : Waist) : 1 / 2 < ((b s).val + t n).re := by
    have hp : 0 < (t n).re := by dsimp [t]; positivity
    simp only [Complex.add_re]
    linarith [(b s).property]
  let bp (n : ℕ) : Waist → RightPlane := fun s => ⟨(b s).val + t n, hplus n s⟩
  have hbp (n : ℕ) : Measurable (bp n) := by
    exact (hb.subtype_val.add_const (t n)).subtype_mk
  let q (n : ℕ) (s : Waist) : ℂ := (t n)⁻¹ * (f s (bp n s).val - f s (b s).val)
  have hq (n : ℕ) : Measurable (q n) := by
    exact ((hf.comp (measurable_id.prodMk (hbp n))).sub
      (hf.comp (measurable_id.prodMk hb))).const_mul ((t n)⁻¹)
  apply measurable_of_tendsto_metrizable hq
  apply tendsto_pi_nhds.mpr
  intro s
  have hh := (hd s (b s)).hasDerivAt.tendsto_slope_zero.comp htn
  simpa only [q, bp, smul_eq_mul, Function.comp_def] using hh

lemma actual_zeta_derivative_exponent_measurable (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) :
    Measurable (fun s : Waist => deriv (Z s) (modelExponent s.val)) := by
  let b : Waist → RightPlane := fun s => ⟨modelExponent s.val, actual_model_exponent_gt_half s⟩
  have hb : Measurable b := model_exponent_complex_continuous.measurable.subtype_mk
  exact derivative_at_parameter_measurable Z (actual_zeta_joint_measurable Z hZ)
    (fun s z => ((hZ s).1 z.val z.property).differentiableAt
      ((rightHalfPlane_isOpen (1 / 2)).mem_nhds z.property))
    b hb

end WP.V5.Spectral.ZetaParameter
