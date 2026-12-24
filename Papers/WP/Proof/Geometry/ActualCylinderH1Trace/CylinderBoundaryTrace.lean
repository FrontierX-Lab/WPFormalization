import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.ModeL2
import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.ComplexModeMinimum
import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.OriginalOuterExtension

/-! Endpoint trace bounds and strong trace limits for the original finite cylinder. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem integrable_on_cylinder_cell (lo hi : ℝ) (f : Plane → ℝ) (hf : Continuous f) :
    Integrable f (cylinderMeasure lo hi) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)

private theorem interval_endpoint_trace {lo hi : ℝ} (h : lo < hi)
    (v : ℝ → ℂ) (hv : ContDiff ℝ 1 v) :
    Real.tanh (hi - lo) * ‖v lo‖ ^ 2 ≤ ∫ r in lo..hi, ‖deriv v r‖ ^ 2 + ‖v r‖ ^ 2 ∧
    Real.tanh (hi - lo) * ‖v hi‖ ^ 2 ≤ ∫ r in lo..hi, ‖deriv v r‖ ^ 2 + ‖v r‖ ^ 2 := by
  let w := hi - lo
  have hw : 0 ≤ w := sub_nonneg.mpr h.le
  let vL : ℝ → ℂ := fun x => v (hi - x)
  let vR : ℝ → ℂ := fun x => v (lo + x)
  have hvL : ContDiff ℝ 1 vL := hv.comp (contDiff_const.sub contDiff_id)
  have hvR : ContDiff ℝ 1 vR := hv.comp (contDiff_const.add contDiff_id)
  have hDL (x : ℝ) : deriv vL x = -(deriv v (hi - x)) := by
    have hx := ((hv.differentiable (by norm_num) (hi - x)).hasDerivAt).scomp x
      ((hasDerivAt_const x hi).sub (hasDerivAt_id x))
    simpa only [vL, Function.comp_def, zero_sub, neg_one_smul] using hx.deriv
  have hDR (x : ℝ) : deriv vR x = deriv v (lo + x) := by
    have hx := ((hv.differentiable (by norm_num) (lo + x)).hasDerivAt).scomp x
      ((hasDerivAt_const x lo).add (hasDerivAt_id x))
    simpa only [vR, Function.comp_def, zero_add, one_smul] using hx.deriv
  have hL := complexModeEnergy_lower_bound 1 w hw vL hvL
  have hR := complexModeEnergy_lower_bound 1 w hw vR hvR
  have hcl : hi - w = lo := by dsimp [w]; ring
  have hcr : lo + w = hi := by dsimp [w]; ring
  simp only [one_mul, complexModeEnergy, one_pow, hDL, norm_neg, vL, hcl] at hL
  simp only [one_mul, complexModeEnergy, one_pow, hDR, vR, hcr] at hR
  rw [intervalIntegral.integral_comp_sub_left
    (fun r => ‖deriv v r‖ ^ 2 + ‖v r‖ ^ 2) hi, hcl, sub_zero] at hL
  rw [intervalIntegral.integral_comp_add_left
    (fun r => ‖deriv v r‖ ^ 2 + ‖v r‖ ^ 2) lo, hcr, add_zero] at hR
  exact ⟨hL, hR⟩

private theorem cylinder_trace_integral_bound {lo hi : ℝ} (h : lo < hi)
    (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) :
    let E := (∫ p, ‖cylinderDX v p‖ ^ 2 ∂cylinderMeasure lo hi) +
      ∫ p, ‖v p‖ ^ 2 ∂cylinderMeasure lo hi
    Real.tanh (hi - lo) * (∫ θ, ‖v (lo, θ)‖ ^ 2 ∂circleMeasure) ≤ E ∧
    Real.tanh (hi - lo) * (∫ θ, ‖v (hi, θ)‖ ^ 2 ∂circleMeasure) ≤ E := by
  let _circleSFinite : SFinite circleMeasure := by unfold circleMeasure; infer_instance
  let D : Plane → ℝ := fun p => ‖cylinderDX v p‖ ^ 2 + ‖v p‖ ^ 2
  have hx : Continuous (cylinderDX v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDi := integrable_on_cylinder_cell lo hi D
    ((hx.norm.pow 2).add (hv.continuous.norm.pow 2))
  have hp : Integrable D ((volume.restrict (Ioo lo hi)).prod circleMeasure) := by
    simpa only [cylinderMeasure, cylinderCell, circleMeasure, Measure.volume_eq_prod,
      Measure.prod_restrict] using hDi
  have hinner : Integrable (fun θ => ∫ r in Ioo lo hi, D (r, θ)) circleMeasure :=
    hp.integral_prod_right
  have hval (x : ℝ) : Integrable (fun θ => ‖v (x, θ)‖ ^ 2) circleMeasure :=
    ((hv.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hE : (∫ θ, (∫ r in Ioo lo hi, D (r, θ)) ∂circleMeasure) =
      (∫ p, ‖cylinderDX v p‖ ^ 2 ∂cylinderMeasure lo hi) +
        ∫ p, ‖v p‖ ^ 2 ∂cylinderMeasure lo hi := by
    rw [← integral_prod_symm D hp, circleMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    exact integral_add (integrable_on_cylinder_cell lo hi _ (hx.norm.pow 2))
      (integrable_on_cylinder_cell lo hi _ (hv.continuous.norm.pow 2))
  have hpt (θ : ℝ) :
      Real.tanh (hi - lo) * ‖v (lo, θ)‖ ^ 2 ≤ ∫ r in Ioo lo hi, D (r, θ) ∧
      Real.tanh (hi - lo) * ‖v (hi, θ)‖ ^ 2 ≤ ∫ r in Ioo lo hi, D (r, θ) := by
    have hs : ContDiff ℝ 1 (fun r : ℝ => v (r, θ)) :=
      hv.comp (contDiff_id.prodMk contDiff_const)
    have htr := interval_endpoint_trace h (fun r => v (r, θ)) hs
    simp_rw [original_radial_slice_deriv v hv] at htr
    rw [show volume.restrict (Ioo lo hi) = volume.restrict (Ioc lo hi) from
      restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le h.le]
    exact htr
  constructor
  · have hL := integral_mono ((hval lo).const_mul (Real.tanh (hi - lo))) hinner
      fun θ => (hpt θ).1
    rwa [integral_const_mul, hE] at hL
  · have hR := integral_mono ((hval hi).const_mul (Real.tanh (hi - lo))) hinner
      fun θ => (hpt θ).2
    rwa [integral_const_mul, hE] at hR

private theorem tanh_width_pos {lo hi : ℝ} (h : lo < hi) : 0 < Real.tanh (hi - lo) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr h)) (Real.cosh_pos _)

private theorem trace_memLp (v : Plane → ℂ) (hv : Continuous v) (x : ℝ) :
    MemLp (fun θ => v (x, θ)) 2 circleMeasure := by
  have hc := hv.comp (continuous_const.prodMk continuous_id :
    Continuous (fun θ : ℝ => (x, θ)))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact (hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

private theorem norm_toLp_squared {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

theorem cylinder_smooth_trace_l2 {lo hi : ℝ} (h : lo < hi) (seq : ℕ → Plane → ℂ)
    (hs : smoothCylinderSequence seq) (hc : cylinderH1Cauchy lo hi seq) :
    ∃ qL qR : ℝ → ℂ, MemLp qL 2 circleMeasure ∧ MemLp qR 2 circleMeasure ∧
      cylinderTraceConverges lo seq qL ∧ cylinderTraceConverges hi seq qR := by
  let τ := Real.tanh (hi - lo)
  have hτ : 0 < τ := tanh_width_pos h
  have traceCauchy (x : ℝ) (hx : x = lo ∨ x = hi) :
      CauchySeq (fun n => (trace_memLp (seq n) (hs n).1.continuous x).toLp
        (fun θ => seq n (x, θ))) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    let δ := min 1 (τ * ε ^ 2 / 4)
    have hδ : 0 < δ := lt_min one_pos (div_pos (mul_pos hτ (sq_pos_of_pos hε)) (by norm_num))
    obtain ⟨N, hN⟩ := hc δ hδ
    refine ⟨N, fun n hn => ?_⟩
    let v := seq n - seq N
    have hv : ContDiff ℝ 1 v := (hs n).1.sub (hs N).1
    have hdx : cylinderDX v = cylinderDX (seq n) - cylinderDX (seq N) := by
      funext p
      rw [cylinderDX, fderiv_sub ((hs n).1.differentiable (by norm_num) p)
        ((hs N).1.differentiable (by norm_num) p)]
      rfl
    have hApprox := hN n N hn le_rfl
    have hm : MemLp v 2 (cylinderMeasure lo hi) :=
      continuous_memLp_modeCell lo hi _ hv.continuous
    have hmx : MemLp (cylinderDX v) 2 (cylinderMeasure lo hi) :=
      continuous_memLp_modeCell lo hi _ ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have h0 : eLpNorm v 2 (cylinderMeasure lo hi) < ENNReal.ofReal δ :=
      lt_of_le_of_lt (le_trans (le_add_right le_rfl) (le_add_right le_rfl)) hApprox
    have h1 : eLpNorm (cylinderDX v) 2 (cylinderMeasure lo hi) < ENNReal.ofReal δ := by
      rw [hdx]
      exact lt_of_le_of_lt (le_trans (le_add_left le_rfl) (le_add_right le_rfl)) hApprox
    have hm0 : ‖hm.toLp v‖ < δ := by
      rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hδ.le]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h0
    have hm1 : ‖hmx.toLp (cylinderDX v)‖ < δ := by
      rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hδ.le]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h1
    have hTraceBound := cylinder_trace_integral_bound h v hv
    have ht := (trace_memLp v hv.continuous x)
    have hsq : τ * ‖ht.toLp (fun θ => v (x, θ))‖ ^ 2 ≤
        ‖hmx.toLp (cylinderDX v)‖ ^ 2 + ‖hm.toLp v‖ ^ 2 := by
      rw [norm_toLp_squared ht, norm_toLp_squared hmx, norm_toLp_squared hm]
      rcases hx with rfl | rfl
      · exact hTraceBound.1
      · exact hTraceBound.2
    have hLt : ‖ht.toLp (fun θ => v (x, θ))‖ < ε := by
      have ha := (sq_lt_sq₀ (norm_nonneg (hm.toLp v)) hδ.le).mpr hm0
      have hb := (sq_lt_sq₀ (norm_nonneg (hmx.toLp (cylinderDX v))) hδ.le).mpr hm1
      have hδ₁ : δ ≤ 1 := min_le_left _ _
      have hδ₂ : δ ≤ τ * ε ^ 2 / 4 := min_le_right _ _
      have hδsq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
      have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hh : τ * ‖ht.toLp (fun θ => v (x, θ))‖ ^ 2 < τ * ε ^ 2 := by
        nlinarith only [ha, hb, hsq, hδ₂, hδsq, mul_pos hτ hεsq]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((mul_lt_mul_iff_right₀ hτ).mp hh)
    rw [dist_eq_norm]
    have hLp : (trace_memLp (seq n) (hs n).1.continuous x).toLp (fun θ => seq n (x, θ)) -
        (trace_memLp (seq N) (hs N).1.continuous x).toLp (fun θ => seq N (x, θ)) =
        ht.toLp (fun θ => v (x, θ)) :=
      (MemLp.toLp_sub (trace_memLp (seq n) (hs n).1.continuous x)
        (trace_memLp (seq N) (hs N).1.continuous x)).symm
    rw [hLp]
    exact hLt
  have traceLimit (x : ℝ) (hx : x = lo ∨ x = hi) :
      ∃ q : ℝ → ℂ, MemLp q 2 circleMeasure ∧ cylinderTraceConverges x seq q := by
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (traceCauchy x hx)
    let hqLp := Lp.memLp q
    refine ⟨q, hqLp, ?_⟩
    have hd := tendsto_iff_edist_tendsto_0.mp hq
    rw [← Lp.toLp_coeFn q hqLp] at hd
    simpa only [cylinderTraceConverges, Lp.edist_toLp_toLp, Pi.sub_def] using hd
  obtain ⟨qL, hqL, htL⟩ := traceLimit lo (Or.inl rfl)
  obtain ⟨qR, hqR, htR⟩ := traceLimit hi (Or.inr rfl)
  exact ⟨qL, qR, hqL, hqR, htL, htR⟩

end WP.V5.Stage1.FermiCollar
