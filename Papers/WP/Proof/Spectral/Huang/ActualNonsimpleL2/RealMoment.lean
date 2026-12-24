import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.SumBound
import Mathlib.Probability.Moments.Variance

/-! Elementary real moment consequences. Analytic integrability is
obtained from a genuine NN moment bound, never from a default integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.NonsimpleL2
variable {α:Type*} [MeasurableSpace α] {μ:Measure α}

theorem normalized_square_lintegral (f:α→ℝ) {g:ℝ} (hg:0<g):
    (∫⁻x,ENNReal.ofReal ((f x/g)^2) ∂μ)=
      (∫⁻x,ENNReal.ofReal ((f x)^2) ∂μ)/ENNReal.ofReal (g^2):=by
  simp_rw [div_pow]
  simp_rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hg)]
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hg)).ne')

theorem real_second_of_nn_bound {f:α→ℝ} (hf:AEStronglyMeasurable f μ)
    {U:ℝ} (hU:0≤U) (hBound:(∫⁻x,ENNReal.ofReal ((f x)^2) ∂μ)≤ENNReal.ofReal U):
    Integrable (fun x=>(f x)^2) μ ∧ (∫x,(f x)^2 ∂μ)≤U:=by
  have hi:Integrable (fun x=>(f x)^2) μ:=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2)
      (Eventually.of_forall (fun x=>sq_nonneg (f x)))).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hU).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x=>sq_nonneg (f x)))]
  exact hBound

/-- Exact centering on a probability space, with genuine square L1. -/
theorem centered_square_integral [IsProbabilityMeasure μ] {f:α→ℝ}
    (hf:Integrable f μ) (hf2:Integrable (fun x=>(f x)^2) μ) (c:ℝ):
    Integrable (fun x=>(f x-c)^2) μ ∧
      (∫x,(f x-c)^2 ∂μ)=(∫x,(f x)^2 ∂μ)-2*c*(∫x,f x ∂μ)+c^2:=by
  have hm:Integrable (fun x=>2*c*f x) μ:=hf.const_mul (2*c)
  have hc:Integrable (fun _x:α=>c^2) μ:=integrable_const _
  have he:(fun x=>(f x-c)^2)=fun x=>(f x)^2-2*c*f x+c^2:=by funext x;ring
  rw [he]
  have hsub:(∫x,(f x)^2-2*c*f x ∂μ)=
      (∫x,(f x)^2 ∂μ)-(∫x,2*c*f x ∂μ):=integral_sub hf2 hm
  have hadd:(∫x,(f x)^2-2*c*f x+c^2 ∂μ)=
      (∫x,(f x)^2-2*c*f x ∂μ)+(∫_x:α,c^2 ∂μ):=integral_add (hf2.sub hm) hc
  exact ⟨(hf2.sub hm).add hc,by rw [hadd,hsub,integral_const_mul];simp⟩

/-- On probability spaces the L1 deviation is bounded by the genuine
L2 deviation. This is only the ordinary moment inequality. -/
theorem integral_abs_le_sqrt_second [IsProbabilityMeasure μ] {f:α→ℝ}
    (hf:AEStronglyMeasurable f μ) (hf2:Integrable (fun x=>(f x)^2) μ):
    Integrable (fun x=>|f x|) μ ∧
      (∫x,|f x| ∂μ)≤Real.sqrt (∫x,(f x)^2 ∂μ):=by
  have hLp:MemLp f 2 μ:=(memLp_two_iff_integrable_sq hf).mpr hf2
  have ha:MemLp (fun x=>|f x|) 2 μ:=by simpa only [Real.norm_eq_abs] using hLp.norm
  have hv:=variance_nonneg (fun x=>|f x|) μ
  rw [variance_eq_sub ha] at hv
  simp only [Pi.pow_apply,sq_abs] at hv
  refine ⟨ha.integrable (by norm_num),?_⟩
  have hs:=Real.sq_sqrt (integral_nonneg (μ:=μ) (fun x=>sq_nonneg (f x)))
  have hs0:=Real.sqrt_nonneg (∫x,(f x)^2 ∂μ)
  nlinarith

/-- A second-moment upper bound with limit at most the square of the
actual first limit forces centering in L2. Finite-prefix behavior is free. -/
theorem centered_square_tendsto_of_upper {X:ℕ→Type*} [∀m,MeasurableSpace (X m)]
    (mu:∀m,Measure (X m)) (F:∀m,X m→ℝ) (c:ℝ) (U:ℕ→ℝ) (L:ℝ)
    (hMean:Tendsto (fun m=>∫x,F m x ∂mu m) atTop (𝓝 c))
    (hU:Tendsto U atTop (𝓝 L)) (hL:L≤c^2)
    (hData:∀ᶠm in atTop,IsProbabilityMeasure (mu m) ∧ Integrable (F m) (mu m) ∧
      Integrable (fun x=>(F m x)^2) (mu m) ∧(∫x,(F m x)^2 ∂mu m)≤U m):
    Tendsto (fun m=>∫x,(F m x-c)^2 ∂mu m) atTop (𝓝 0):=by
  have hRight:Tendsto (fun m=>U m-2*c*(∫x,F m x ∂mu m)+c^2-(L-c^2))
      atTop (𝓝 0):=by
    have ht:Tendsto (fun m=>U m-2*c*(∫x,F m x ∂mu m)+c^2-(L-c^2))
        atTop (𝓝 (L-2*c*c+c^2-(L-c^2))):=
      ((hU.sub ((tendsto_const_nhds (x:=2*c)).mul hMean)).add_const (c^2)).sub_const (L-c^2)
    have he:L-2*c*c+c^2-(L-c^2)=0:=by ring
    rwa [he] at ht
  apply squeeze_zero' (Eventually.of_forall (fun m=>integral_nonneg (fun x=>sq_nonneg (F m x-c))))
    ?_ hRight
  filter_upwards [hData] with m hm
  have : IsProbabilityMeasure (mu m):=hm.1
  rw [(centered_square_integral hm.2.1 hm.2.2.1 c).2]
  linarith [hm.2.2.2]

/-- The ordinary probability-space L2-to-L1 step for the same varying
family. Its integrability requirements are retained and discharged by the
actual source consumer. -/
theorem centered_abs_tendsto_of_square {X:ℕ→Type*} [∀m,MeasurableSpace (X m)]
    (mu:∀m,Measure (X m)) (F:∀m,X m→ℝ) (c:ℝ)
    (h2:Tendsto (fun m=>∫x,(F m x-c)^2 ∂mu m) atTop (𝓝 0))
    (hData:∀ᶠm in atTop,IsProbabilityMeasure (mu m) ∧
      AEStronglyMeasurable (F m) (mu m) ∧Integrable (fun x=>(F m x-c)^2) (mu m)):
    Tendsto (fun m=>∫x,|F m x-c| ∂mu m) atTop (𝓝 0):=by
  have hs:Tendsto (fun m=>Real.sqrt (∫x,(F m x-c)^2 ∂mu m)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h2
  apply squeeze_zero' (Eventually.of_forall (fun m=>integral_nonneg (fun x=>abs_nonneg (F m x-c))))
    ?_ hs
  filter_upwards [hData] with m hm
  have : IsProbabilityMeasure (mu m):=hm.1
  exact (integral_abs_le_sqrt_second (hm.2.1.sub aestronglyMeasurable_const) hm.2.2).2

end WP.V5.NonsimpleL2
