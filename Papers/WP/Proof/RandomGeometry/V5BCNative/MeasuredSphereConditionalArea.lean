import Papers.WP.Proof.Probability.V5ConditionalProbabilityTransportStatements
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereContourMetric

/-! The actual (Y.13) area and root match obtained from the original
conditional contour time and original area sample in one metric embedding. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian

open Set Filter Metric MeasureTheory ProbabilityTheory
open WP.V5.Brownian.Classical.ConditionalTransport
open scoped unitInterval ENNReal Topology ProbabilityTheory

/-- The same quantile-resampled pair produces the projected WP area
marginal and the uniform-code sphere area marginal, conditionally on the
original surface and contour, as a genuine measurable kernel. -/
theorem finite_sphere_conditional_area_coupling {Ω Y E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace E]
    [StandardBorelSpace Y] [Nonempty Y]
    (ρ : Kernel Ω (I × Y)) [IsMarkovKernel ρ]
    (trim : Ω × Y → E) (p : Ω × I → E) (hTrim : Measurable trim) (hp : Measurable p) :
    ∃ γ : Kernel Ω (E × E),
      IsMarkovKernel γ ∧
      (∀ ω, γ ω = (resamplingMeasure ρ ω).map (fun z => (trim (ω,z.2),p (ω,z.1)))) ∧
      (∀ ω, γ.fst ω = (ρ ω).map (fun z => trim (ω,z.2))) ∧
      (∀ ω, γ.snd ω = (volume : Measure I).map (fun u => p (ω,u))) := by
  obtain ⟨R,hR,hRdef,hU,_,hTY,_⟩ := conditional_resampling_kernel ρ
  let : IsMarkovKernel R := hR
  let R' : Kernel (Ω × Ω) (I × Y) := R.comap (Prod.fst : Ω × Ω → Ω) measurable_fst
  let lift : Kernel Ω (Ω × (I × Y)) := (Kernel.id : Kernel Ω Ω) ⊗ₖ R'
  let F (w : Ω × (I × Y)) := (trim (w.1,w.2.2),p (w.1,w.2.1))
  have hF : Measurable F := (hTrim.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk
    (hp.comp (measurable_fst.prodMk measurable_snd.fst))
  let γ := lift.map F
  have hMap (ω : Ω) : γ ω = (R ω).map (fun z => (trim (ω,z.2),p (ω,z.1))) := by
    have hFω : Measurable (fun z : I × Y => (trim (ω,z.2),p (ω,z.1))) :=
      (hTrim.comp (measurable_const.prodMk measurable_snd)).prodMk
        (hp.comp (measurable_const.prodMk measurable_fst))
    ext A hA
    rw [Kernel.map_apply' lift hF ω hA,Kernel.compProd_apply (hF hA),Kernel.id_apply,
      lintegral_dirac' ω (Kernel.measurable_kernel_prodMk_left' (hF hA) ω),
      Kernel.comap_apply R measurable_fst]
    exact (Measure.map_apply hFω hA).symm
  have hM : IsMarkovKernel γ := by
    refine ⟨fun ω => ?_⟩
    rw [hMap]
    exact (Measure.isProbabilityMeasure_map_iff
      (((hTrim.comp (measurable_const.prodMk measurable_snd)).prodMk
        (hp.comp (measurable_const.prodMk measurable_fst))).aemeasurable)).mpr inferInstance
  refine ⟨γ,hM,fun ω => by rw [hMap,hRdef],?_,?_⟩
  · intro ω
    have hFω : Measurable (fun z : I × Y => (trim (ω,z.2),p (ω,z.1))) :=
      (hTrim.comp (measurable_const.prodMk measurable_snd)).prodMk
        (hp.comp (measurable_const.prodMk measurable_fst))
    have hTω : Measurable (fun z : I × Y => trim (ω,z.2)) :=
      hTrim.comp (measurable_const.prodMk measurable_snd)
    have hQω : Measurable (fun z : I × Y => (quantile ρ.fst ω z.1,z.2)) :=
      ((measurable_quantile ρ.fst).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
    rw [Kernel.fst_apply,hMap ω,Measure.map_map measurable_fst hFω,← hTY ω,
      Measure.map_map hTω hQω]
    rfl
  · intro ω
    have hFω : Measurable (fun z : I × Y => (trim (ω,z.2),p (ω,z.1))) :=
      (hTrim.comp (measurable_const.prodMk measurable_snd)).prodMk
        (hp.comp (measurable_const.prodMk measurable_fst))
    have hPω : Measurable (fun u : I => p (ω,u)) :=
      hp.comp (measurable_const.prodMk measurable_id)
    have hRfst : (R ω).map Prod.fst = (volume : Measure I) := by
      rw [← Kernel.fst_apply,hU,Kernel.const_apply]
    rw [Kernel.snd_apply,hMap ω,Measure.map_map measurable_snd hFω,← hRfst,
      Measure.map_map hPω measurable_fst]
    rfl

/-- The distance between the two particular coupled root samples in
(Y.13), in the same ambient metric as the Hausdorff and transport estimates. -/
theorem finite_sphere_conditional_root_distance {E : Type*} [MetricSpace E]
    (Y PY zT pT pU : E) (κ : ℝ) (hCode : dist zT pT ≤ κ) :
    dist PY pU ≤ dist PY Y+dist Y zT+κ+dist pT pU := by
  have h₀ := dist_triangle PY Y pU
  have h₁ := dist_triangle Y zT pU
  have h₂ := dist_triangle zT pT pU
  linarith only [h₀,h₁,h₂,hCode]

end WP.V5.Brownian
