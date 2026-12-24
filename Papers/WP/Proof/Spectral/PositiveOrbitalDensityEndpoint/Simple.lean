import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Weights

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.Task2.CoefficientsWindows Set Filter MeasureTheory
open WP.V5.Stage1.SmallWaist

lemma waistWeight_measurable (f : ℝ→ℝ) (hf : Measurable f) : Measurable (simpleWaistWeight f) := by
  unfold simpleWaistWeight
  apply Measurable.tsum
  intro m
  fun_prop

/-- The genuine cap and Bessel bound is uniform through x_c and y_0.
It is produced before every test and controls the original L*J_H integrand. -/
lemma simple_profile_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (R : ℝ) :
    ∃D : ℝ,0<D ∧ ∀(f : ℝ→ℝ)(Y : ℝ),Y∈Icc (0 : ℝ) y₀ →
      ∀x∈Icc (0 : ℝ) xCritical,∀L∈Icc (0 : ℝ) R,
        |L*boundaryFactor Y L*(planarCapSeries P G L x).re*simpleWaistWeight f L| ≤
          D*(L*|simpleWaistWeight f L|) := by
  obtain ⟨B,hB,hb⟩:=boundaryFactor_uniform_compact_bound R
  obtain ⟨C,hC,hc⟩:=cap_closed_box_bound P G R
  refine ⟨B*C,mul_pos hB (zero_lt_one.trans_le hC),?_⟩
  intro f Y hY x hx L hL
  have hbk : |boundaryFactor Y L| *|(planarCapSeries P G L x).re| ≤B*C := by
    apply mul_le_mul _ (hc x hx L hL) (abs_nonneg _) hB.le
    simpa only [abs_of_pos (boundaryFactor_pos Y L)] using hb Y hY L hL
  calc
    _ = (|boundaryFactor Y L| *|(planarCapSeries P G L x).re|)*(L*|simpleWaistWeight f L|) := by
      simp only [abs_mul,abs_of_nonneg hL.1]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbk (mul_nonneg hL.1 (abs_nonneg _))

lemma source_integrand_box_integrable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f)
    (heven : Function.Even f) (lam : ℝ) (hlam : 0<lam) (R : ℝ) :
    IntegrableOn (SimpleFunctional.sourceIntegrand P G lam f) (Icc (0 : ℝ) R) := by
  apply (integrableOn_Icc_iff_integrableOn_Ioc).mpr
  exact (SimpleFunctional.source_integrand_integrable P G f hsmooth hcompact heven lam hlam).mono_set
    Ioc_subset_Ioi_self

lemma critical_simple_box_integrable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f)
    (heven : Function.Even f) (R : ℝ) :
    IntegrableOn (criticalSimpleIntegrand P G f) (Icc (0 : ℝ) R) := by
  obtain ⟨D,_hD,hbound⟩:=simple_profile_box_bound P G R
  have hdom := (waist_jacobian_integrable_box f hsmooth hcompact heven R).const_mul D
  have hb : Continuous (fun L : ℝ=>boundaryFactor y₀ L) := by
    simpa only [Function.comp_def,id] using boundaryFactor_joint_continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ=>(⟨y₀,⟨y₀_pos.le,le_rfl⟩⟩ : Icc (0 : ℝ) y₀))).prodMk continuous_id)
  have hm : Measurable (fun L : ℝ=>L*boundaryFactor y₀ L*
      (planarCapSeries P G (max L 0) xCritical).re*simpleWaistWeight f L) :=
    ((measurable_id.mul hb.measurable).mul
      (cap_closed_clipped_measurable P G xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩)).mul
        (waistWeight_measurable f hsmooth.continuous.measurable)
  have hmeas : AEStronglyMeasurable (criticalSimpleIntegrand P G f) (volume.restrict (Icc (0 : ℝ) R)) := by
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    simp only [criticalSimpleIntegrand,max_eq_left hL.1]
  apply hdom.mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  rw [Real.norm_eq_abs]
  exact hbound f y₀ ⟨y₀_pos.le,le_rfl⟩ xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩ L hL

lemma source_integrand_eq_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (f : ℝ→ℝ) (R : ℝ) (hzero : ∀t,R<t → f t=0) :
    (∫L in Ioi (0 : ℝ),SimpleFunctional.sourceIntegrand P G lam f L)=
      ∫L in Icc (0 : ℝ) R,SimpleFunctional.sourceIntegrand P G lam f L := by
  have hz : ∀t∈Ioi (0 : ℝ)\Ioc 0 R,SimpleFunctional.sourceIntegrand P G lam f t=0 := by
    intro t ht
    have hnot:=ht.2
    simp only [mem_Ioc,not_and] at hnot
    rw [SimpleFunctional.sourceIntegrand,
      waist_weight_zero_of_support_bound f R hzero t ht.1 (lt_of_not_ge (hnot ht.1)),mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz]
  exact integral_Icc_eq_integral_Ioc.symm

lemma critical_simple_eq_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (R : ℝ) (hzero : ∀t,R<t → f t=0) :
    (∫L in Ioi (0 : ℝ),criticalSimpleIntegrand P G f L)=
      ∫L in Icc (0 : ℝ) R,criticalSimpleIntegrand P G f L := by
  have hz : ∀t∈Ioi (0 : ℝ)\Ioc 0 R,criticalSimpleIntegrand P G f t=0 := by
    intro t ht
    have hnot:=ht.2
    simp only [mem_Ioc,not_and] at hnot
    rw [criticalSimpleIntegrand,
      waist_weight_zero_of_support_bound f R hzero t ht.1 (lt_of_not_ge (hnot ht.1)),mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz]
  exact integral_Icc_eq_integral_Ioc.symm

/-- Original simple integral at the endpoint is actually finite. -/
theorem critical_simple_integrable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f)
    (heven : Function.Even f) : IntegrableOn (criticalSimpleIntegrand P G f) (Ioi (0 : ℝ)) := by
  obtain ⟨R,_B,_hR,_hB,_hb,hzero⟩:=
    WP.V5.CoefficientsVolume.SimpleWaist.compact_test_bounds f hsmooth.continuous hcompact
  have hi := (critical_simple_box_integrable P G f hsmooth hcompact heven R).mono_set Ioc_subset_Icc_self
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro t ht
  have hnot:=ht.2
  simp only [mem_Ioc,not_and] at hnot
  rw [criticalSimpleIntegrand,
    waist_weight_zero_of_support_bound f R hzero t ht.1 (lt_of_not_ge (hnot ht.1)),mul_zero]

lemma simple_integral_tendsto (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f)
    (heven : Function.Even f) :
    Tendsto (fun lam : ℝ=>∫L in Ioi (0 : ℝ),SimpleFunctional.sourceIntegrand P G lam f L) atTop
      (𝓝 (∫L in Ioi (0 : ℝ),criticalSimpleIntegrand P G f L)) := by
  obtain ⟨R,_B,_hR,_hB,_hb,hzero⟩:=
    WP.V5.CoefficientsVolume.SimpleWaist.compact_test_bounds f hsmooth.continuous hcompact
  obtain ⟨D,_hD,hbound⟩:=simple_profile_box_bound P G R
  have hdom := (waist_jacobian_integrable_box f hsmooth hcompact heven R).const_mul D
  have ht : Tendsto (fun lam : ℝ=>∫L in Icc (0 : ℝ) R,SimpleFunctional.sourceIntegrand P G lam f L)
      atTop (𝓝 (∫L in Icc (0 : ℝ) R,criticalSimpleIntegrand P G f L)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (μ:=volume.restrict (Icc (0 : ℝ) R)) (fun L=>D*(L*|simpleWaistWeight f L|))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact (source_integrand_box_integrable P G f hsmooth hcompact heven lam hlam R).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      rw [Real.norm_eq_abs]
      exact hbound f (densityY lam)
        ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1,(WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
        (XR (densityY lam)) ⟨(PositiveFunctional.actual_density_normalization lam hlam).1.1.le,
          (PositiveFunctional.actual_density_normalization lam hlam).1.2.le⟩ L hL
    · exact hdom
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      exact ((tendsto_const_nhds.mul (boundaryFactor_tendsto_critical L)).mul
        (cap_tendsto_critical P G L hL.1)).mul tendsto_const_nhds
  have he : (fun lam : ℝ=>∫L in Ioi (0 : ℝ),SimpleFunctional.sourceIntegrand P G lam f L)=
      (fun lam : ℝ=>∫L in Icc (0 : ℝ) R,SimpleFunctional.sourceIntegrand P G lam f L) :=
    funext (fun lam=>source_integrand_eq_box P G lam f R hzero)
  rw [he,critical_simple_eq_box P G f R hzero]
  exact ht

/-- The physical lambda/(P*x) factor becomes exactly 1/(P*x_c). -/
theorem simple_div_tendsto (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f)
    (heven : Function.Even f) :
    Tendsto (fun lam : ℝ=>fullLimit P G lam f/lam) atTop (𝓝 (criticalSimpleFunctional P G f)) := by
  have hx:=parent_tendsto_closed.mono_right nhdsWithin_le_nhds
  have hden : (2*Real.pi^2)*xCritical≠0 :=
    mul_ne_zero (by positivity) WP.Analysis.xCritical_pos_parameter.ne'
  have hp:=(tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1 : ℝ)) atTop (𝓝 (1 : ℝ))).div
    (tendsto_const_nhds.mul hx) hden
  have ht:=hp.mul (simple_integral_tendsto P G f hsmooth hcompact heven)
  unfold criticalSimpleFunctional
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [SimpleFunctional.fullLimit_eq_source]
  symm
  calc
    _ = (lam/lam)/((2*Real.pi^2)*XR (densityY lam))*
      (∫L in Ioi (0 : ℝ),SimpleFunctional.sourceIntegrand P G lam f L) := by ring
    _ = _ := by rw [div_self hlam.ne'];rfl

end WP.V5.Stage1.OrbitalEndpoint
