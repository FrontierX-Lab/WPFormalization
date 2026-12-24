import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualHolomorphicDominatedIntegral
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ContinuousWeakHolomorphic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! A square-integrable physical envelope lets the exact separated model
kernel be tested by original L² data throughout the spectral half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

/-- The exact fixed-measure Green coefficient is holomorphic under the
same L² envelope used to compare its physical rows across the waist. -/
theorem physical_kernel_matrix_analyticOnNhd {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : Set ℂ) (hV : IsOpen V) (K : ℂ → X → ℂ)
    (hK : ∀ z ∈ V, MemLp (K z) 2 μ)
    (B : X → ℝ) (hB : MemLp B 2 μ)
    (hDom : ∀ᵐ x ∂μ, ∀ z ∈ V, ‖K z x‖ ≤ ‖B x‖)
    (hHol : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => K z x) V)
    (v : X → ℂ) (hv : MemLp v 2 μ) :
    AnalyticOnNhd ℂ (fun z => ∫ x, K z x * v x ∂μ) V := by
  classical
  let F (z : ℂ) (x : X) := K z x * v x
  let G (z : ℂ) (x : X) := if z ∈ V then F z x else 0
  let b (x : X) := ‖B x‖ * ‖v x‖
  have hb : Integrable b μ := hB.norm.integrable_mul hv.norm
  have hM (z : ℂ) : AEStronglyMeasurable (G z) μ := by
    by_cases hz : z ∈ V
    · have hGF : G z = F z := funext (fun _ => ite_eq_left hz)
      rw [hGF]
      change AEStronglyMeasurable (K z * v) μ
      exact (hK z hz).aestronglyMeasurable.mul hv.aestronglyMeasurable
    · simpa only [G, ite_eq_right hz] using aestronglyMeasurable_const (b := (0 : ℂ)) (μ := μ)
  have hG : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => G z x) V := hHol.mono fun x hx => by
    exact (hx.mul_const (v x)).congr (fun z hz => ite_eq_left hz)
  have hD : ∀ᵐ x ∂μ, ∀ z ∈ V, ‖G z x‖ ≤ b x := hDom.mono fun x hx z hz => by
    rw [show G z x = F z x from ite_eq_left hz, show ‖F z x‖ = ‖K z x‖ * ‖v x‖ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_right (hx z hz) (norm_nonneg _)
  have h := WP.Analysis.differentiableOn_integral_of_holomorphic_dominated hV hM hG hD hb
  exact (h.congr fun z hz => integral_congr_ae
    (Eventually.of_forall fun x => (show G z x = F z x from ite_eq_left hz).symm)).analyticOnNhd hV

/-- The two-dimensional physical Green product gives the actual matrix
coefficients, allowing the original bounded operator itself to be tested
holomorphically throughout a local spectral window. -/
theorem physical_kernel_operator_analyticOnNhd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν]
    (V : Set ℂ) (hV : IsOpen V) (K : ℂ → X × Y → ℂ)
    (hK : ∀ z ∈ V, MemLp (K z) 2 (μ.prod ν))
    (B : X × Y → ℝ) (hB : MemLp B 2 (μ.prod ν))
    (hDom : ∀ᵐ x ∂μ.prod ν, ∀ z ∈ V, ‖K z x‖ ≤ ‖B x‖)
    (hHol : ∀ᵐ x ∂μ.prod ν, DifferentiableOn ℂ (fun z => K z x) V)
    (A : ℂ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (hA : ContinuousOn A V)
    (hRead : ∀ z ∈ V, ∀ f : Lp ℂ 2 ν, A z f =ᵐ[μ] fun x => ∫ y, K z (x,y) * f y ∂ν) :
    AnalyticOnNhd ℂ A V := by
  let L (p : Lp ℂ 2 μ × Lp ℂ 2 ν) : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) →L[ℂ] ℂ :=
    (innerSL ℂ p.1).comp ((ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ)) p.2)
  have hSep (S T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (h : ∀ p, L p S = L p T) : S = T := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact h (x,y)
  apply analyticOnNhd_of_continuous_separating_coefficients V hV A hA L hSep
  intro p
  let W (x : X × Y) := p.2 x.2 * star (p.1 x.1)
  have hWM : AEStronglyMeasurable W (μ.prod ν) :=
    (Lp.aestronglyMeasurable p.2).comp_snd.mul (Lp.aestronglyMeasurable p.1).comp_fst.star
  have hU := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p.1)).mp (Lp.memLp p.1)
  have hV' := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p.2)).mp (Lp.memLp p.2)
  have hW : MemLp W 2 (μ.prod ν) := (memLp_two_iff_integrable_sq_norm hWM).mpr (by
    simpa only [W,norm_mul,norm_star,mul_pow,mul_comm] using hU.mul_prod hV')
  have hScalar := physical_kernel_matrix_analyticOnNhd (μ.prod ν) V hV K hK B hB hDom hHol W hW
  apply hScalar.differentiableOn.congr
  intro z hz
  change inner ℂ p.1 (A z p.2) = ∫ x, K z x * W x ∂μ.prod ν
  have hInt : Integrable (fun x => K z x * W x) (μ.prod ν) :=
    (hK z hz).integrable_mul hW
  rw [MeasureTheory.L2.inner_def, integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [hRead z hz p.2] with x h
  rw [RCLike.inner_apply,h,← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [W,Complex.star_def]; ring

end WP.V5.Spectral.SchulzeExact
