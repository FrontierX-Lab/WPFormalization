import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace WP.V5.NonsimpleL2
variable {α:Type*} [MeasurableSpace α] {μ:Measure α}

/-- The elementary two-term L2 difference estimate, with actual square
integrability. It does not use positivity of the two functions. -/
theorem square_difference_integral {f q:α→ℝ}
    (hf:AEStronglyMeasurable f μ) (hq:AEStronglyMeasurable q μ)
    (hf2:Integrable (fun x=>(f x)^2) μ) (hq2:Integrable (fun x=>(q x)^2) μ):
    Integrable (fun x=>(f x-q x)^2) μ ∧
      (∫x,(f x-q x)^2 ∂μ)≤2*(∫x,(f x)^2 ∂μ)+2*(∫x,(q x)^2 ∂μ):=by
  have hInt:Integrable (fun x=>(f x-q x)^2) μ:=
    (((memLp_two_iff_integrable_sq hf).mpr hf2).sub
      ((memLp_two_iff_integrable_sq hq).mpr hq2)).integrable_sq
  have hiU:Integrable (fun x=>2*(f x)^2+2*(q x)^2) μ:=
    (hf2.const_mul 2).add (hq2.const_mul 2)
  refine ⟨hInt,?_⟩
  calc
    _≤∫x,2*(f x)^2+2*(q x)^2 ∂μ:=integral_mono hInt hiU (fun x=>by nlinarith [sq_nonneg (f x+q x)])
    _=_:=by
      rw [integral_add (hf2.const_mul 2) (hq2.const_mul 2),integral_const_mul,integral_const_mul]

/-- Two genuine centered L2 limits give their signed difference limit.
All measurability and integrability are supplied by the actual caller. -/
theorem square_difference_tendsto {X:ℕ→Type*} [∀m,MeasurableSpace (X m)]
    (mu:∀m,Measure (X m)) (F Q:∀m,X m→ℝ)
    (hF:Tendsto (fun m=>∫x,(F m x)^2 ∂mu m) atTop (𝓝 0))
    (hQ:Tendsto (fun m=>∫x,(Q m x)^2 ∂mu m) atTop (𝓝 0))
    (hData:∀ᶠm in atTop,AEStronglyMeasurable (F m) (mu m) ∧
      AEStronglyMeasurable (Q m) (mu m) ∧Integrable (fun x=>(F m x)^2) (mu m) ∧
      Integrable (fun x=>(Q m x)^2) (mu m)):
    Tendsto (fun m=>∫x,(F m x-Q m x)^2 ∂mu m) atTop (𝓝 0):=by
  have hUpper:Tendsto (fun m=>2*(∫x,(F m x)^2 ∂mu m)+2*(∫x,(Q m x)^2 ∂mu m))
      atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hF).add ((tendsto_const_nhds (x:=(2:ℝ))).mul hQ)
  apply squeeze_zero' (Eventually.of_forall (fun m=>integral_nonneg (fun x=>sq_nonneg (F m x-Q m x))))
    ?_ hUpper
  filter_upwards [hData] with m hm
  exact (square_difference_integral hm.1 hm.2.1 hm.2.2.1 hm.2.2.2).2

end WP.V5.NonsimpleL2
